// Guarded stateful GFIR rewrites (R2 ShiftToRingFifo, R4 MaskIsolatedTable).
// Soundness of the underlying parameterized state-refinement theorems is
// machine-checked offline in Lean 4 (formal-model/PycHwModel). This pass
// enforces module formal_contract rewrite_policy, ASAP7 7nm cost cutoffs,
// and exact SSA structural/guard preconditions before rewriting GFIR storage.
#include "pycircuit/Dialect/GFIR/StructuredProgram.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/Dominance.h"
#include "mlir/IR/SymbolTable.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Support/MathExtras.h"
#include <algorithm>
#include <optional>
#include <string>

using namespace mlir;

namespace acir::gfir {
namespace {

bool isRewriteForbiddenByContract(ModuleOp module) {
  auto contract = module->getAttrOfType<DictionaryAttr>("formal_contract");
  if (!contract)
    return false;
  auto policy = contract.getAs<StringAttr>("rewrite_policy");
  return policy && policy.getValue() == "forbid";
}

Value resolveRuleCaptureValue(Value v) {
  while (auto arg = dyn_cast<BlockArgument>(v)) {
    auto rule = dyn_cast<RuleOp>(arg.getOwner()->getParentOp());
    if (!rule || arg.getArgNumber() >= rule.getCaptures().size())
      break;
    v = rule.getCaptures()[arg.getArgNumber()];
  }
  return v;
}

Value unwrapZextAndCaptures(Value v) {
  for (unsigned depth = 0; depth < 32; ++depth) {
    v = resolveRuleCaptureValue(v);
    auto resize = v.getDefiningOp<ac::BitsResizeOp>();
    if (resize && resize.getMode() == "zext") {
      v = resize.getInput();
      continue;
    }
    break;
  }
  return v;
}

std::optional<uint64_t> constantU64(Value v) {
  v = resolveRuleCaptureValue(v);
  if (auto c = v.getDefiningOp<ac::BitsConstantOp>()) {
    auto num = ac::directBitsConstantInteger(c.getValue());
    uint64_t val = 0;
    if (!num || num.getCanonicalValue().getAsInteger(10, val))
      return std::nullopt;
    return val;
  }
  if (auto c4 = v.getDefiningOp<ac::BitsConstant4Op>()) {
    StringRef pat = c4.getPattern();
    if (pat.empty() || pat.size() > 64 ||
        pat.find_first_not_of("01") != StringRef::npos)
      return std::nullopt;
    uint64_t val = 0;
    for (char ch : pat)
      val = (val << 1) | uint64_t(ch == '1');
    return val;
  }
  if (auto resize = v.getDefiningOp<ac::BitsResizeOp>()) {
    if (resize.getMode() == "zext")
      return constantU64(resize.getInput());
  }
  return std::nullopt;
}

bool isAllZeroConstant(Value v, unsigned depth = 0) {
  if (!v || depth > 32)
    return false;
  v = resolveRuleCaptureValue(v);
  if (auto num = constantU64(v))
    return *num == 0;
  Operation *op = v.getDefiningOp();
  if (!op)
    return false;
  if (auto c = dyn_cast<ac::BitsConstantOp>(op)) {
    auto num = ac::directBitsConstantInteger(c.getValue());
    return num && num.getCanonicalValue() == "0";
  }
  if (auto c4 = dyn_cast<ac::BitsConstant4Op>(op))
    return !c4.getPattern().empty() &&
           c4.getPattern().find_first_not_of('0') == StringRef::npos;
  if (auto resize = dyn_cast<ac::BitsResizeOp>(op))
    return isAllZeroConstant(resize.getInput(), depth + 1);
  if (auto splat = dyn_cast<ac::TableSplatOp>(op))
    return isAllZeroConstant(splat.getInput(), depth + 1);
  if (auto create = dyn_cast<ac::TableCreateOp>(op))
    return llvm::all_of(create.getInputs(), [&](Value elem) {
      return isAllZeroConstant(elem, depth + 1);
    });
  if (auto st = dyn_cast<ac::StructCreateOp>(op))
    return llvm::all_of(st->getOperands(), [&](Value field) {
      return isAllZeroConstant(field, depth + 1);
    });
  return false;
}

bool sameCanonicalIndex(Value lhs, Value rhs, unsigned depth = 0) {
  if (depth > 16)
    return false;
  lhs = unwrapZextAndCaptures(lhs);
  rhs = unwrapZextAndCaptures(rhs);
  if (lhs == rhs)
    return true;
  auto cL = constantU64(lhs);
  auto cR = constantU64(rhs);
  if (cL && cR)
    return *cL == *cR;
  auto gL = lhs.getDefiningOp<ac::StructGetOp>();
  auto gR = rhs.getDefiningOp<ac::StructGetOp>();
  if (gL && gR && gL.getFieldAttr() == gR.getFieldAttr())
    return sameCanonicalIndex(gL.getValue(), gR.getValue(), depth + 1);
  return false;
}

bool valueDependsOn(Value root, Value target) {
  SmallVector<Value, 8> work{root};
  llvm::DenseSet<Value> seen;
  while (!work.empty()) {
    Value cur = work.pop_back_val();
    if (!seen.insert(cur).second)
      continue;
    if (cur == target)
      return true;
    cur = resolveRuleCaptureValue(cur);
    if (cur == target)
      return true;
    if (Operation *op = cur.getDefiningOp())
      work.append(op->operand_begin(), op->operand_end());
  }
  return false;
}

bool isReadOfVar(Value v, StringAttr varSym) {
  v = unwrapZextAndCaptures(v);
  auto read = v.getDefiningOp<ReadOp>();
  return read && read.getStateAttr().getValue() == varSym.getValue();
}

ac::StaticExprAttr makeLiteralStaticExpr(OpBuilder &builder, ModuleOp module,
                                         uint64_t value) {
  auto named = [&](StringRef k, Attribute a) {
    return builder.getNamedAttr(k, a);
  };
  auto str = [&](StringRef s) { return builder.getStringAttr(s); };
  auto location = builder.getDictionaryAttr(
      {named("path", module.getSourceOwner().getAs<StringAttr>("path")),
       named("line", builder.getI64IntegerAttr(1)),
       named("column", builder.getI64IntegerAttr(1)),
       named("end_line", builder.getI64IntegerAttr(1)),
       named("end_column", builder.getI64IntegerAttr(1))});
  auto site = builder.getDictionaryAttr(
      {named("definition", FlatSymbolRefAttr::get(module.getSymNameAttr())),
       named("ast_path", builder.getArrayAttr({}))});
  auto origin = builder.getDictionaryAttr(
      {named("site", site), named("expansion", builder.getArrayAttr({}))});
  auto number = ac::MathIntAttr::get(
      builder.getContext(), llvm::APSInt(llvm::APInt(64, value), false));
  return ac::StaticExprAttr::get(
      builder.getContext(),
      builder.getDictionaryAttr(
          {named("kind", str("literal")),
           named("location", location),
           named("origin", origin),
           named("value",
                 builder.getDictionaryAttr(
                     {named("kind", str("integer")), named("value", number)}))}));
}

Operation *makeOp(OpBuilder &builder, Location loc, StringRef name,
                  ValueRange operands = {}, TypeRange types = {},
                  ArrayRef<NamedAttribute> attrs = {}) {
  OperationState state(loc, name);
  state.addOperands(operands);
  state.addTypes(types);
  state.addAttributes(attrs);
  return builder.create(state);
}

Value makeBitsConst4(OpBuilder &builder, Location loc, Type bitsType,
                     unsigned width, uint64_t value) {
  llvm::APInt ap(width, value);
  std::string pat(width, '0');
  for (unsigned i = 0; i < width; ++i)
    if (ap[i])
      pat[width - 1 - i] = '1';
  return makeOp(builder, loc, ac::BitsConstant4Op::getOperationName(), {},
                {bitsType},
                {builder.getNamedAttr("pattern", builder.getStringAttr(pat))})
      ->getResult(0);
}

Value makeBitsConst2(OpBuilder &builder, Location loc, ModuleOp module,
                     Type bitsType, uint64_t value) {
  auto expr = makeLiteralStaticExpr(builder, module, value);
  return makeOp(builder, loc, ac::BitsConstantOp::getOperationName(), {},
                {bitsType}, {builder.getNamedAttr("value", expr)})
      ->getResult(0);
}

FailureOr<Value> buildAllXInitializer(OpBuilder &builder, Location loc,
                                      Type type,
                                      const ac::HardwareAnalysis &hardware,
                                      Operation *site) {
  if (isa<ac::BitsType>(type)) {
    auto w = hardware.getPackedWidth(type, {}, site);
    if (failed(w) || *w == 0)
      return failure();
    std::string pat(*w, 'x');
    return makeOp(builder, loc, ac::BitsConstant4Op::getOperationName(), {},
                  {type},
                  {builder.getNamedAttr("pattern", builder.getStringAttr(pat))})
        ->getResult(0);
  }
  if (auto st = dyn_cast<ac::StructType>(type)) {
    auto decl = hardware.lookupStruct(st);
    if (!decl)
      return failure();
    SmallVector<Value> fields;
    for (Attribute raw : decl.getFields()) {
      auto dict = cast<DictionaryAttr>(raw);
      Type ft = dict.getAs<TypeAttr>("type").getValue();
      auto fv = buildAllXInitializer(builder, loc, ft, hardware, site);
      if (failed(fv))
        return failure();
      fields.push_back(*fv);
    }
    return makeOp(builder, loc, ac::StructCreateOp::getOperationName(), fields,
                  {type})
        ->getResult(0);
  }
  if (auto tbl = dyn_cast<ac::TableType>(type)) {
    auto elem =
        buildAllXInitializer(builder, loc, tbl.getElementType(), hardware, site);
    if (failed(elem))
      return failure();
    return makeOp(builder, loc, ac::TableSplatOp::getOperationName(), {*elem},
                  {type}, {builder.getNamedAttr("shape", tbl.getShape())})
        ->getResult(0);
  }
  return failure();
}

// ---------------------------------------------------------------------------
// Rule R4: MaskIsolatedUnresetTable
// ---------------------------------------------------------------------------

enum class MaskBitPolarity { None, BitIsOne, BitIsZero };

// Recognizes `((mask >> idx) & 1) != 0` (-> BitIsOne) or `== 0` (-> BitIsZero)
// where `mask` reads `maskSym` and `idx` canonically equals `expectedIdx`.
MaskBitPolarity matchMaskBitTest(Value cond, StringAttr maskSym,
                                 Value expectedIdx) {
  cond = resolveRuleCaptureValue(cond);
  auto cmp = cond.getDefiningOp<ac::BitsCompareOp>();
  if (!cmp || (cmp.getPredicate() != "eq" && cmp.getPredicate() != "ne"))
    return MaskBitPolarity::None;

  Value bitExpr;
  std::optional<uint64_t> cmpConst;
  if (auto c = constantU64(cmp.getRhs())) {
    bitExpr = cmp.getLhs();
    cmpConst = *c;
  } else if (auto c = constantU64(cmp.getLhs())) {
    bitExpr = cmp.getRhs();
    cmpConst = *c;
  } else {
    return MaskBitPolarity::None;
  }
  if (*cmpConst != 0 && *cmpConst != 1)
    return MaskBitPolarity::None;

  bitExpr = unwrapZextAndCaptures(bitExpr);
  auto andOp = bitExpr.getDefiningOp<ac::BitsBinaryOp>();
  if (!andOp || andOp.getOpcode() != "and")
    return MaskBitPolarity::None;

  Value shiftExpr;
  auto cL = constantU64(andOp.getLhs());
  auto cR = constantU64(andOp.getRhs());
  if (cR && *cR == 1)
    shiftExpr = andOp.getLhs();
  else if (cL && *cL == 1)
    shiftExpr = andOp.getRhs();
  else
    return MaskBitPolarity::None;

  shiftExpr = unwrapZextAndCaptures(shiftExpr);
  auto lshr = shiftExpr.getDefiningOp<ac::BitsBinaryOp>();
  if (!lshr || lshr.getOpcode() != "lshr")
    return MaskBitPolarity::None;
  if (!isReadOfVar(lshr.getLhs(), maskSym))
    return MaskBitPolarity::None;
  // Ensure the mask read is from the module graph (committed pre-step mask)
  // rather than an uncommitted intermediate write.
  Value rawMaskRead = unwrapZextAndCaptures(lshr.getLhs());
  auto readOp = rawMaskRead.getDefiningOp<ReadOp>();
  if (!readOp || !isa<ModuleOp>(readOp->getParentOp()))
    return MaskBitPolarity::None;
  if (!sameCanonicalIndex(lshr.getRhs(), expectedIdx))
    return MaskBitPolarity::None;

  bool isEq = cmp.getPredicate() == "eq";
  if ((isEq && *cmpConst == 1) || (!isEq && *cmpConst == 0))
    return MaskBitPolarity::BitIsOne;
  return MaskBitPolarity::BitIsZero;
}

bool verifyMaskedReadUsers(Value current, Value rootLookup, StringAttr maskSym,
                           Value readIdx, unsigned depth = 0) {
  if (depth > 8)
    return false;
  for (OpOperand &use : current.getUses()) {
    Operation *user = use.getOwner();
    if (auto proj = dyn_cast<ac::StructGetOp>(user)) {
      if (!verifyMaskedReadUsers(proj.getResult(), rootLookup, maskSym, readIdx,
                                 depth + 1))
        return false;
      continue;
    }
    auto sel = dyn_cast<ac::BitsSelectOp>(user);
    if (!sel || use.getOperandNumber() == 0)
      return false;
    auto pol = matchMaskBitTest(sel.getCondition(), maskSym, readIdx);
    if (pol == MaskBitPolarity::BitIsOne) {
      if (use.getOperandNumber() != 1)
        return false;
      Value fallback = sel.getFalseValue();
      if (!isAllZeroConstant(fallback) || valueDependsOn(fallback, rootLookup))
        return false;
    } else if (pol == MaskBitPolarity::BitIsZero) {
      if (use.getOperandNumber() != 2)
        return false;
      Value fallback = sel.getTrueValue();
      if (!isAllZeroConstant(fallback) || valueDependsOn(fallback, rootLookup))
        return false;
    } else {
      return false;
    }
  }
  return true;
}

// Matches `old_mask | (1 << idx)` returning `idx` if matched.
std::optional<Value> matchMaskBitSet(Value expr, StringAttr maskSym) {
  expr = resolveRuleCaptureValue(expr);
  auto orOp = expr.getDefiningOp<ac::BitsBinaryOp>();
  if (!orOp || orOp.getOpcode() != "or")
    return std::nullopt;

  auto extractShiftIdx = [&](Value side, Value other) -> std::optional<Value> {
    if (!isReadOfVar(other, maskSym))
      return std::nullopt;
    side = resolveRuleCaptureValue(side);
    auto shl = side.getDefiningOp<ac::BitsBinaryOp>();
    if (!shl || shl.getOpcode() != "shl")
      return std::nullopt;
    auto one = constantU64(shl.getLhs());
    if (!one || *one != 1)
      return std::nullopt;
    return shl.getRhs();
  };

  if (auto idx = extractShiftIdx(orOp.getRhs(), orOp.getLhs()))
    return idx;
  return extractShiftIdx(orOp.getLhs(), orOp.getRhs());
}

struct R4Plan {
  VarOp tableVar;
  SmallVector<WriteOp, 2> splatClears;
};

std::optional<R4Plan>
tryMatchR4ForTable(ModuleOp module, const StructuredDefinition &definition,
                   VarOp tblVar, uint64_t nSlots,
                   const ac::HardwareAnalysis &hardware) {
  const auto &clocked = *definition.clocked;
  FlatSymbolRefAttr tblRef = FlatSymbolRefAttr::get(tblVar.getSymNameAttr());

  SmallVector<ReadOp, 2> tblReads;
  SmallVector<WriteOp, 4> tblWrites;
  RuleOp writerRule;
  bool badTblAccess = false;
  module.walk([&](Operation *op) {
    if (badTblAccess)
      return;
    if (auto r = dyn_cast<ReadOp>(op)) {
      if (r.getStateAttr().getRootReference() == tblVar.getSymNameAttr()) {
        if (r.getStateAttr() != tblRef)
          badTblAccess = true;
        else
          tblReads.push_back(r);
      }
    } else if (auto w = dyn_cast<WriteOp>(op)) {
      if (w.getStateAttr().getRootReference() == tblVar.getSymNameAttr()) {
        auto rule = w->getParentOfType<RuleOp>();
        if (w.getStateAttr() != tblRef || w.getFieldsAttr() ||
            w.getRowFieldsAttr() || !rule ||
            (writerRule && writerRule != rule)) {
          badTblAccess = true;
        } else {
          writerRule = rule;
          tblWrites.push_back(w);
        }
      }
    } else if (auto call = dyn_cast<CallOp>(op)) {
      if (auto bindings = call.getBindingsAttr()) {
        for (Attribute b : bindings)
          if (auto sym = dyn_cast<SymbolRefAttr>(b);
              sym && sym.getRootReference() == tblVar.getSymNameAttr())
            badTblAccess = true;
      }
    }
  });
  if (badTblAccess || tblWrites.empty())
    return std::nullopt;

  for (VarOp candidateMask : clocked.variables) {
    if (candidateMask == tblVar || candidateMask.getResetValue() ||
        candidateMask->hasAttr("reset_kind"))
      continue;
    if (!isa<ac::BitsType>(candidateMask.getInitial().getType()))
      continue;
    auto maskW = hardware.getPackedWidth(candidateMask.getInitial().getType(),
                                         {}, candidateMask);
    if (failed(maskW) || *maskW != nSlots ||
        !isAllZeroConstant(candidateMask.getInitial()))
      continue;

    StringAttr maskSym = candidateMask.getSymNameAttr();
    bool readsOk = true;
    for (ReadOp tr : tblReads) {
      if (tr.getValue().use_empty())
        continue;
      if (!isa<ModuleOp>(tr->getParentOp())) {
        readsOk = false;
        break;
      }
      for (OpOperand &use : tr.getValue().getUses()) {
        Operation *u = use.getOwner();
        Value ridx;
        Value lookupVal;
        if (auto get = dyn_cast<ac::TableGetOp>(u)) {
          if (use.getOperandNumber() != 0 || !get.getInRange().use_empty()) {
            readsOk = false;
            break;
          }
          ridx = get.getIndex();
          lookupVal = get.getValue();
        } else if (auto tread = dyn_cast<ac::TableReadOp>(u)) {
          if (use.getOperandNumber() != 0) {
            readsOk = false;
            break;
          }
          ridx = tread.getIndex();
          lookupVal = tread.getValue();
        } else {
          readsOk = false;
          break;
        }
        auto rw = hardware.getPackedWidth(ridx.getType(), {}, u);
        if (failed(rw) || *rw >= 64 || (uint64_t{1} << *rw) > nSlots) {
          readsOk = false;
          break;
        }
        if (!verifyMaskedReadUsers(lookupVal, lookupVal, maskSym, ridx)) {
          readsOk = false;
          break;
        }
      }
      if (!readsOk)
        break;
    }
    if (!readsOk)
      continue;

    // Inspect all accesses to candidateMask and correlate block-by-block with tblWrites.
    FlatSymbolRefAttr maskRef = FlatSymbolRefAttr::get(maskSym);
    SmallVector<WriteOp, 4> maskWrites;
    bool maskUsesOk = true;
    module.walk([&](Operation *op) {
      if (!maskUsesOk)
        return;
      if (auto r = dyn_cast<ReadOp>(op)) {
        if (r.getStateAttr().getRootReference() == maskSym &&
            r.getStateAttr() != maskRef)
          maskUsesOk = false;
      } else if (auto mw = dyn_cast<WriteOp>(op)) {
        if (mw.getStateAttr().getRootReference() == maskSym) {
          auto rule = mw->getParentOfType<RuleOp>();
          if (mw.getStateAttr() != maskRef || mw.getIndex() ||
              mw.getFieldsAttr() || mw.getRowFieldsAttr() || !rule ||
              rule != writerRule)
            maskUsesOk = false;
          else
            maskWrites.push_back(mw);
        }
      } else if (auto call = dyn_cast<CallOp>(op)) {
        if (auto bindings = call.getBindingsAttr()) {
          for (Attribute b : bindings)
            if (auto sym = dyn_cast<SymbolRefAttr>(b);
                sym && sym.getRootReference() == maskSym)
              maskUsesOk = false;
        }
      }
    });
    if (!maskUsesOk || maskWrites.empty())
      continue;

    llvm::DenseMap<Block *, SmallVector<WriteOp, 2>> maskWritesByBlock;
    for (WriteOp mw : maskWrites)
      maskWritesByBlock[mw->getBlock()].push_back(mw);
    llvm::DenseMap<Block *, SmallVector<WriteOp, 2>> tblWritesByBlock;
    for (WriteOp tw : tblWrites)
      tblWritesByBlock[tw->getBlock()].push_back(tw);

    R4Plan plan{tblVar, {}};
    bool writesMatched = true;
    for (const auto &[blk, tws] : tblWritesByBlock) {
      auto mIt = maskWritesByBlock.find(blk);
      if (mIt == maskWritesByBlock.end() || mIt->second.size() != 1 ||
          tws.size() != 1) {
        writesMatched = false;
        break;
      }
      WriteOp tw = tws.front();
      WriteOp mw = mIt->second.front();
      if (Value widx = tw.getIndex()) {
        auto ww = hardware.getPackedWidth(widx.getType(), {}, tw);
        if (failed(ww) || *ww >= 64 || (uint64_t{1} << *ww) > nSlots) {
          writesMatched = false;
          break;
        }
        auto setIdx = matchMaskBitSet(mw.getValue(), maskSym);
        if (!setIdx || !sameCanonicalIndex(*setIdx, widx)) {
          writesMatched = false;
          break;
        }
      } else {
        if (!isAllZeroConstant(tw.getValue()) ||
            !isAllZeroConstant(mw.getValue())) {
          writesMatched = false;
          break;
        }
        plan.splatClears.push_back(tw);
      }
    }
    if (!writesMatched)
      continue;

    // Every mask write block without a table write must simply clear mask = 0.
    for (const auto &[blk, mws] : maskWritesByBlock) {
      if (tblWritesByBlock.contains(blk))
        continue;
      WriteOp mw = mws.empty() ? WriteOp() : mws.front();
      if (mws.size() != 1 || !isAllZeroConstant(mw.getValue())) {
        writesMatched = false;
        break;
      }
    }
    if (!writesMatched)
      continue;

    return plan;
  }
  return std::nullopt;
}

bool applyR4Plans(ModuleOp module, ArrayRef<R4Plan> plans,
                  const ac::HardwareAnalysis &hardware) {
  bool changed = false;
  for (const R4Plan &plan : plans) {
    VarOp tblVar = plan.tableVar;
    OpBuilder builder(tblVar);
    auto xInit = buildAllXInitializer(builder, tblVar.getLoc(),
                                      tblVar.getInitial().getType(), hardware,
                                      tblVar);
    if (failed(xInit))
      continue;
    Value oldInit = tblVar.getInitial();
    tblVar.getInitialMutable().assign(*xInit);
    tblVar->setAttr("reset_kind", builder.getStringAttr("none"));
    tblVar->setAttr("init_kind", builder.getStringAttr("unspecified"));
    for (WriteOp splatClear : plan.splatClears) {
      Value deadVal = splatClear.getValue();
      splatClear.erase();
      if (Operation *def = deadVal.getDefiningOp(); def && def->use_empty())
        def->erase();
    }
    if (Operation *oldDef = oldInit.getDefiningOp();
        oldDef && oldDef->use_empty())
      oldDef->erase();
    changed = true;
  }
  return changed;
}

// ---------------------------------------------------------------------------
// Rule R2: ShiftToRingFifo
// ---------------------------------------------------------------------------

struct R2Plan {
  ModuleOp module;
  RuleOp rule;
  SmallVector<VarOp> slotVars;
  VarOp countVar;
  unsigned elemWidth = 0;
  unsigned countWidth = 0;
  IfOp clearIf; // optional top-level `if clear:`
  Block *shiftBlock = nullptr;
  Value pushVal;
  Value popVal;
  Value inDataVal;
  SmallVector<ReadOp, 2> headOutputReads;
  SmallVector<WriteOp> clearSlotWrites;
  SmallVector<WriteOp> shiftSlotWrites;
};

bool matchBinPred(Value v, StringRef opcode, Value a, Value b) {
  auto bin = v.getDefiningOp<ac::BitsBinaryOp>();
  if (!bin || bin.getOpcode() != opcode)
    return false;
  return (bin.getLhs() == a && bin.getRhs() == b) ||
         (bin.getLhs() == b && bin.getRhs() == a);
}

std::optional<R2Plan>
tryMatchR2ForModule(const StructuredDefinition &definition,
                    const ac::HardwareAnalysis &hardware,
                    StatefulRewriteOptions options) {
  ModuleOp module = definition.module;
  if (isRewriteForbiddenByContract(module) || !definition.clocked ||
      definition.explicitDomains || definition.hasChecks() ||
      !definition.inputAvailability.empty() ||
      !definition.outputAvailability.empty() ||
      !definition.childStates.empty() || !definition.incomingStates.empty() ||
      !module.getBody().front().getOps<InstanceOp>().empty())
    return std::nullopt;

  const auto &clocked = *definition.clocked;
  if (clocked.rules.size() != 1 || !clocked.methods.empty() ||
      !clocked.boundVariables.empty() || !clocked.fifos.empty() ||
      !clocked.memories.empty() || clocked.variables.size() < 9)
    return std::nullopt;

  const auto &ruleInfo = clocked.rules.front();
  if (ruleInfo.sampled || !ruleInfo.requirements.empty() ||
      !ruleInfo.checks.empty() || !ruleInfo.assertions.empty() ||
      !ruleInfo.observations.empty())
    return std::nullopt;
  RuleOp rule = ruleInfo.operation;

  // Group `<prefix><idx>` scalar zero-initialized state variables for 0..N-1.
  llvm::StringMap<llvm::DenseMap<uint64_t, VarOp>> prefixGroups;
  for (VarOp var : clocked.variables) {
    if (var.getResetValue() || var->hasAttr("reset_kind") ||
        !isa<ac::BitsType>(var.getInitial().getType()) ||
        !isAllZeroConstant(var.getInitial()))
      return std::nullopt;
    StringRef sym = var.getSymName();
    size_t pos = sym.size();
    while (pos > 0 && llvm::isDigit(sym[pos - 1]))
      --pos;
    if (pos == 0 || pos == sym.size())
      continue;
    uint64_t idx = 0;
    if (sym.drop_front(pos).getAsInteger(10, idx))
      continue;
    prefixGroups[sym.take_front(pos)][idx] = var;
  }

  StringRef bestPrefix;
  size_t depth = 0;
  for (const auto &entry : prefixGroups) {
    if (entry.second.size() > depth) {
      bestPrefix = entry.first();
      depth = entry.second.size();
    }
  }
  if (depth < 8 || clocked.variables.size() != depth + 1)
    return std::nullopt;

  const auto &slotMap = prefixGroups[bestPrefix];
  SmallVector<VarOp> slotVars(depth);
  llvm::DenseSet<Operation *> slotVarSet;
  unsigned elemWidth = 0;
  for (size_t i = 0; i < depth; ++i) {
    auto it = slotMap.find(i);
    if (it == slotMap.end())
      return std::nullopt;
    VarOp sv = it->second;
    auto w = hardware.getPackedWidth(sv.getInitial().getType(), {}, sv);
    if (failed(w) || *w < 4 || (i > 0 && *w != elemWidth))
      return std::nullopt;
    elemWidth = unsigned(*w);
    slotVars[i] = sv;
    slotVarSet.insert(sv);
  }

  // Enforce ASAP7 7nm cost-model cutoffs from rule_pack.json!
  if (options.optimizationGoal == "fmax") {
    if (depth < 16 || depth > 32)
      return std::nullopt;
  }

  VarOp countVar;
  for (VarOp var : clocked.variables) {
    if (!slotVarSet.contains(var))
      countVar = var;
  }
  if (!countVar)
    return std::nullopt;
  auto cw =
      hardware.getPackedWidth(countVar.getInitial().getType(), {}, countVar);
  if (failed(cw) || *cw < 2 || *cw >= 64 || (uint64_t{1} << *cw) <= depth)
    return std::nullopt;

  // Graph-level reads of slotVars[0..N-1] must all be unused.
  for (Operation &op : module.getBody().front()) {
    if (auto r = dyn_cast<ReadOp>(op)) {
      for (VarOp sv : slotVars) {
        if (r.getStateAttr().getValue() == sv.getSymName() &&
            !r.getValue().use_empty())
          return std::nullopt;
      }
    }
  }

  R2Plan plan;
  plan.module = module;
  plan.rule = rule;
  plan.slotVars = std::move(slotVars);
  plan.countVar = countVar;
  plan.elemWidth = elemWidth;
  plan.countWidth = unsigned(*cw);
  StringAttr countSym = countVar.getSymNameAttr();
  StringAttr s0Sym = plan.slotVars[0].getSymNameAttr();

  Block &ruleBody = rule.getBody().front();
  // Locate top-level `if clear:` (if present) vs direct shift body.
  IfOp topIf;
  for (Operation &op : ruleBody.without_terminator()) {
    if (auto ifOp = dyn_cast<IfOp>(op)) {
      if (topIf)
        return std::nullopt;
      topIf = ifOp;
    }
  }

  auto isCountNonZero = [&](Value v) -> bool {
    auto cmp = v.getDefiningOp<ac::BitsCompareOp>();
    if (!cmp || cmp.getPredicate() != "ne")
      return false;
    return (isReadOfVar(cmp.getLhs(), countSym) &&
            constantU64(cmp.getRhs()) == std::optional<uint64_t>(0)) ||
           (isReadOfVar(cmp.getRhs(), countSym) &&
            constantU64(cmp.getLhs()) == std::optional<uint64_t>(0));
  };

  auto isCountLessDepth = [&](Value v) -> bool {
    auto cmp = v.getDefiningOp<ac::BitsCompareOp>();
    return cmp && cmp.getPredicate() == "ult" &&
           isReadOfVar(cmp.getLhs(), countSym) &&
           constantU64(cmp.getRhs()) == std::optional<uint64_t>(depth);
  };

  // Before `topIf` (when present), no writes may occur and ONLY `s0` may be read
  // (and every read of `s0` must be masked by `count != 0`).
  if (topIf) {
    for (Operation &op : ruleBody.without_terminator()) {
      if (&op == topIf.getOperation())
        continue;
      if (isa<WriteOp>(op))
        return std::nullopt;
      if (auto r = dyn_cast<ReadOp>(op)) {
        StringRef st = r.getStateAttr().getValue();
        if (st == countSym.getValue())
          continue;
        if (st != s0Sym.getValue())
          return std::nullopt; // Violates fifo_head_read_only!
        for (OpOperand &use : r.getValue().getUses()) {
          auto sel = dyn_cast<ac::BitsSelectOp>(use.getOwner());
          if (!sel || use.getOperandNumber() != 1 ||
              !isCountNonZero(sel.getCondition()) ||
              !isAllZeroConstant(sel.getFalseValue()))
            return std::nullopt;
        }
        plan.headOutputReads.push_back(r);
      }
    }

    // Verify `then` branch of `topIf` clears s0..s_{N-1} and count to 0.
    Block &clearBlk = topIf.getThenBody().front();
    llvm::DenseSet<StringRef> clearedSlots;
    bool clearedCount = false;
    for (Operation &op : clearBlk.without_terminator()) {
      if (auto w = dyn_cast<WriteOp>(op)) {
        if (w.getIndex() || w.getFieldsAttr() || !isAllZeroConstant(w.getValue()))
          return std::nullopt;
        StringRef st = w.getStateAttr().getValue();
        if (st == countSym.getValue()) {
          if (clearedCount)
            return std::nullopt;
          clearedCount = true;
        } else {
          clearedSlots.insert(st);
          plan.clearSlotWrites.push_back(w);
        }
      } else if (!isMemoryEffectFree(&op)) {
        return std::nullopt;
      }
    }
    if (!clearedCount || clearedSlots.size() != depth ||
        plan.clearSlotWrites.size() != depth)
      return std::nullopt;
    for (VarOp sv : plan.slotVars)
      if (!clearedSlots.contains(sv.getSymName()))
        return std::nullopt;

    plan.clearIf = topIf;
    plan.shiftBlock = &topIf.getElseBody().front();
  } else {
    plan.shiftBlock = &ruleBody;
  }

  // Analyze `plan.shiftBlock`: verify `s0..s_{N-1}` shift-and-insert writes,
  // guarded `push` / `pop`, and `count` +1 / -1 update.
  llvm::DenseMap<StringRef, WriteOp> slotWrites;
  SmallVector<IfOp, 2> countIfs;
  for (Operation &op : plan.shiftBlock->without_terminator()) {
    if (auto w = dyn_cast<WriteOp>(op)) {
      if (w.getIndex() || w.getFieldsAttr())
        return std::nullopt;
      StringRef st = w.getStateAttr().getValue();
      if (!slotWrites.try_emplace(st, w).second)
        return std::nullopt;
    } else if (auto ifOp = dyn_cast<IfOp>(op)) {
      countIfs.push_back(ifOp);
    } else if (auto r = dyn_cast<ReadOp>(op)) {
      if (!topIf && r.getStateAttr().getValue() == s0Sym.getValue()) {
        // Distinguish output head read (masked by count != 0) from shift read.
        bool allMaskedOut = !r.getValue().use_empty() &&
                            llvm::all_of(r.getValue().getUses(), [&](OpOperand &u) {
                              auto sel = dyn_cast<ac::BitsSelectOp>(u.getOwner());
                              return sel && u.getOperandNumber() == 1 &&
                                     isCountNonZero(sel.getCondition()) &&
                                     isAllZeroConstant(sel.getFalseValue());
                            });
        if (allMaskedOut)
          plan.headOutputReads.push_back(r);
      }
    } else if (!isMemoryEffectFree(&op)) {
      return std::nullopt;
    }
  }
  if (slotWrites.size() != depth)
    return std::nullopt;

  Value pushVal;
  Value popVal;
  Value inDataVal;
  Value insIdxVal;
  plan.shiftSlotWrites.resize(depth);

  for (size_t i = 0; i < depth; ++i) {
    auto it = slotWrites.find(plan.slotVars[i].getSymName());
    if (it == slotWrites.end())
      return std::nullopt;
    WriteOp w = it->second;
    plan.shiftSlotWrites[i] = w;
    auto outerSel = w.getValue().getDefiningOp<ac::BitsSelectOp>();
    if (!outerSel)
      return std::nullopt;

    if (!inDataVal)
      inDataVal = outerSel.getTrueValue();
    else if (outerSel.getTrueValue() != inDataVal)
      return std::nullopt;

    // Condition must be `push & (ins_idx == i)`.
    auto condAnd = outerSel.getCondition().getDefiningOp<ac::BitsBinaryOp>();
    if (!condAnd || condAnd.getOpcode() != "and")
      return std::nullopt;

    ac::BitsCompareOp idxCmp;
    Value candPush;
    if (auto c = condAnd.getRhs().getDefiningOp<ac::BitsCompareOp>()) {
      idxCmp = c;
      candPush = condAnd.getLhs();
    } else if (auto c = condAnd.getLhs().getDefiningOp<ac::BitsCompareOp>()) {
      idxCmp = c;
      candPush = condAnd.getRhs();
    } else {
      return std::nullopt;
    }
    if (!idxCmp || idxCmp.getPredicate() != "eq")
      return std::nullopt;
    Value candInsIdx;
    if (constantU64(idxCmp.getRhs()) == std::optional<uint64_t>(i))
      candInsIdx = idxCmp.getLhs();
    else if (constantU64(idxCmp.getLhs()) == std::optional<uint64_t>(i))
      candInsIdx = idxCmp.getRhs();
    else
      return std::nullopt;

    if (!pushVal)
      pushVal = candPush;
    else if (candPush != pushVal)
      return std::nullopt;

    if (!insIdxVal)
      insIdxVal = candInsIdx;
    else if (candInsIdx != insIdxVal)
      return std::nullopt;

    // False arm must be `after_pop_i = select(pop, (i+1 < N ? read(s_{i+1}) : 0), read(s_i))`.
    auto popSel = outerSel.getFalseValue().getDefiningOp<ac::BitsSelectOp>();
    if (!popSel)
      return std::nullopt;
    if (!popVal)
      popVal = popSel.getCondition();
    else if (popSel.getCondition() != popVal)
      return std::nullopt;

    if (!isReadOfVar(popSel.getFalseValue(), plan.slotVars[i].getSymNameAttr()))
      return std::nullopt;
    if (i + 1 < depth) {
      if (!isReadOfVar(popSel.getTrueValue(),
                       plan.slotVars[i + 1].getSymNameAttr()))
        return std::nullopt;
    } else {
      if (!isAllZeroConstant(popSel.getTrueValue()))
        return std::nullopt;
    }
  }

  // Verify `pop` is `(count != 0) & out_ready` (no underflow!).
  auto popAnd = popVal.getDefiningOp<ac::BitsBinaryOp>();
  if (!popAnd || popAnd.getOpcode() != "and" ||
      (!isCountNonZero(popAnd.getLhs()) && !isCountNonZero(popAnd.getRhs())))
    return std::nullopt;

  // Verify `push` is `in_valid & in_ready` where `in_ready` is `(count < N)` or `(count < N) | pop` (no overflow!).
  auto pushAnd = pushVal.getDefiningOp<ac::BitsBinaryOp>();
  if (!pushAnd || pushAnd.getOpcode() != "and")
    return std::nullopt;
  auto isValidInReady = [&](Value rdy) -> bool {
    if (isCountLessDepth(rdy))
      return true;
    auto orOp = rdy.getDefiningOp<ac::BitsBinaryOp>();
    if (!orOp || orOp.getOpcode() != "or")
      return false;
    return (isCountLessDepth(orOp.getLhs()) && orOp.getRhs() == popVal) ||
           (isCountLessDepth(orOp.getRhs()) && orOp.getLhs() == popVal);
  };
  if (!isValidInReady(pushAnd.getLhs()) && !isValidInReady(pushAnd.getRhs()))
    return std::nullopt;

  // Verify `ins_idx` is `select(pop, count - 1, count)`.
  auto insSel = insIdxVal.getDefiningOp<ac::BitsSelectOp>();
  if (!insSel || insSel.getCondition() != popVal ||
      !isReadOfVar(insSel.getFalseValue(), countSym))
    return std::nullopt;
  auto countSub1 = insSel.getTrueValue().getDefiningOp<ac::BitsBinaryOp>();
  if (!countSub1 || countSub1.getOpcode() != "sub" ||
      !isReadOfVar(countSub1.getLhs(), countSym) ||
      constantU64(countSub1.getRhs()) != std::optional<uint64_t>(1))
    return std::nullopt;

  // Ensure no extra unverified reads of `s1..s_{N-1}` exist anywhere in `shiftBlock`.
  llvm::DenseSet<Operation *> allowedShiftReads;
  for (WriteOp w : plan.shiftSlotWrites) {
    auto outerSel = w.getValue().getDefiningOp<ac::BitsSelectOp>();
    auto popSel = outerSel.getFalseValue().getDefiningOp<ac::BitsSelectOp>();
    if (Operation *rF = popSel.getFalseValue().getDefiningOp())
      allowedShiftReads.insert(rF);
    if (Operation *rT = popSel.getTrueValue().getDefiningOp())
      if (isa<ReadOp>(rT))
        allowedShiftReads.insert(rT);
  }
  for (ReadOp hr : plan.headOutputReads)
    allowedShiftReads.insert(hr);

  bool straySlotRead = false;
  plan.shiftBlock->walk([&](ReadOp r) {
    StringRef st = r.getStateAttr().getValue();
    if (st != countSym.getValue() && !allowedShiftReads.contains(r))
      straySlotRead = true;
  });
  if (straySlotRead)
    return std::nullopt;

  // Verify `countIfs` update `count` by +1 on `push & ~pop` and -1 on `~push & pop`.
  if (countIfs.size() != 1)
    return std::nullopt;
  IfOp outerCntIf = countIfs.front();
  auto isNot = [](Value v, Value target) {
    auto u = v.getDefiningOp<ac::BitsUnaryOp>();
    return u && u.getOpcode() == "not" && u.getInput() == target;
  };
  auto isPushAndNotPop = [&](Value c) {
    auto b = c.getDefiningOp<ac::BitsBinaryOp>();
    return b && b.getOpcode() == "and" &&
           ((b.getLhs() == pushVal && isNot(b.getRhs(), popVal)) ||
            (b.getRhs() == pushVal && isNot(b.getLhs(), popVal)));
  };
  auto isNotPushAndPop = [&](Value c) {
    auto b = c.getDefiningOp<ac::BitsBinaryOp>();
    return b && b.getOpcode() == "and" &&
           ((b.getLhs() == popVal && isNot(b.getRhs(), pushVal)) ||
            (b.getRhs() == popVal && isNot(b.getLhs(), pushVal)));
  };
  auto checkCountDelta = [&](Block &blk, StringRef opKind) -> bool {
    WriteOp cwOp;
    for (Operation &op : blk.without_terminator()) {
      if (auto w = dyn_cast<WriteOp>(op)) {
        if (cwOp || w.getStateAttr().getValue() != countSym.getValue() ||
            w.getIndex() || w.getFieldsAttr())
          return false;
        cwOp = w;
      } else if (auto r = dyn_cast<ReadOp>(op)) {
        if (r.getStateAttr().getValue() != countSym.getValue())
          return false;
      } else if (!isMemoryEffectFree(&op)) {
        return false;
      }
    }
    if (!cwOp)
      return false;
    auto bin = cwOp.getValue().getDefiningOp<ac::BitsBinaryOp>();
    return bin && bin.getOpcode() == opKind &&
           isReadOfVar(bin.getLhs(), countSym) &&
           constantU64(bin.getRhs()) == std::optional<uint64_t>(1);
  };
  if (!isPushAndNotPop(outerCntIf.getPredicate()) ||
      !checkCountDelta(outerCntIf.getThenBody().front(), "add"))
    return std::nullopt;
  Block &elseCntBlk = outerCntIf.getElseBody().front();
  IfOp innerCntIf;
  for (Operation &op : elseCntBlk.without_terminator()) {
    if (auto ifOp = dyn_cast<IfOp>(op)) {
      if (innerCntIf)
        return std::nullopt;
      innerCntIf = ifOp;
    } else if (!isMemoryEffectFree(&op)) {
      return std::nullopt;
    }
  }
  if (!innerCntIf || !isNotPushAndPop(innerCntIf.getPredicate()) ||
      !checkCountDelta(innerCntIf.getThenBody().front(), "sub") ||
      !llvm::all_of(innerCntIf.getElseBody().front().without_terminator(),
                    [](Operation &op) { return isMemoryEffectFree(&op); }))
    return std::nullopt;

  plan.pushVal = pushVal;
  plan.popVal = popVal;
  plan.inDataVal = inDataVal;
  return plan;
}

void applyR2Plan(const R2Plan &plan) {
  ModuleOp module = plan.module;
  RuleOp rule = plan.rule;
  Location loc = rule.getLoc();
  MLIRContext *ctx = module.getContext();
  const uint64_t depth = plan.slotVars.size();
  const unsigned ptrWidth = std::max<unsigned>(1, llvm::Log2_64_Ceil(depth));

  llvm::StringSet<> existingSyms;
  for (Operation &op : module.getBody().front())
    if (auto sym = op.getAttrOfType<StringAttr>("sym_name"))
      existingSyms.insert(sym.getValue());
  auto uniqueSym = [&](StringRef base) -> StringAttr {
    std::string name = base.str();
    for (unsigned idx = 1; !existingSyms.insert(name).second; ++idx)
      name = (base + "_" + Twine(idx)).str();
    return StringAttr::get(ctx, name);
  };

  StringAttr ringMemSym = uniqueSym("ring_mem");
  StringAttr ringHeadSym = uniqueSym("ring_head");
  StringAttr ringTailSym = uniqueSym("ring_tail");

  OpBuilder graphBuilder(plan.countVar);
  VarOp firstSlot = plan.slotVars[0];
  Type elemType = firstSlot.getInitial().getType();
  Type bitType =
      ac::BitsType::get(ctx, makeLiteralStaticExpr(graphBuilder, module, 1));
  Type ptrType = ac::BitsType::get(
      ctx, makeLiteralStaticExpr(graphBuilder, module, ptrWidth));
  ArrayAttr shape = graphBuilder.getArrayAttr(
      {makeLiteralStaticExpr(graphBuilder, module, depth)});
  auto tableType = ac::TableType::get(ctx, shape, elemType);

  // 1. Declare `@ring_mem` (reset-free, uninitialized 'x'), `@ring_head`, `@ring_tail`.
  Value xElem =
      makeOp(graphBuilder, loc, ac::BitsConstant4Op::getOperationName(), {},
             {elemType},
             {graphBuilder.getNamedAttr(
                 "pattern",
                 graphBuilder.getStringAttr(std::string(plan.elemWidth, 'x')))})
          ->getResult(0);
  Value xTable = makeOp(graphBuilder, loc, ac::TableSplatOp::getOperationName(),
                        {xElem}, {tableType},
                        {graphBuilder.getNamedAttr("shape", shape)})
                     ->getResult(0);
  makeOp(graphBuilder, loc, VarOp::getOperationName(), {xTable}, {},
         {graphBuilder.getNamedAttr("sym_name", ringMemSym),
          graphBuilder.getNamedAttr("reset_kind",
                                    graphBuilder.getStringAttr("none")),
          graphBuilder.getNamedAttr("init_kind",
                                    graphBuilder.getStringAttr("unspecified"))});

  Value zeroPtrInit =
      makeBitsConst4(graphBuilder, loc, ptrType, ptrWidth, 0);
  makeOp(graphBuilder, loc, VarOp::getOperationName(), {zeroPtrInit}, {},
         {graphBuilder.getNamedAttr("sym_name", ringHeadSym)});
  Value zeroTailInit =
      makeBitsConst4(graphBuilder, loc, ptrType, ptrWidth, 0);
  makeOp(graphBuilder, loc, VarOp::getOperationName(), {zeroTailInit}, {},
         {graphBuilder.getNamedAttr("sym_name", ringTailSym)});

  // 2. Read `ring_mem[ring_head]` in module graph and capture scalar head element into `rule`.
  graphBuilder.setInsertionPoint(rule);
  Value graphMem =
      makeOp(graphBuilder, loc, ReadOp::getOperationName(), {}, {tableType},
             {graphBuilder.getNamedAttr("state",
                                        FlatSymbolRefAttr::get(ringMemSym))})
          ->getResult(0);
  Value graphHead =
      makeOp(graphBuilder, loc, ReadOp::getOperationName(), {}, {ptrType},
             {graphBuilder.getNamedAttr("state",
                                        FlatSymbolRefAttr::get(ringHeadSym))})
          ->getResult(0);
  Value graphHeadElem =
      makeOp(graphBuilder, loc, ac::TableGetOp::getOperationName(),
             {graphMem, graphHead}, {elemType, bitType})
          ->getResult(0);

  SmallVector<Value> captures(rule.getCaptures());
  captures.push_back(graphHeadElem);
  BlockArgument capturedHead =
      rule.getBody().front().addArgument(elemType, loc);
  rule->setOperands(captures);
  rule->setAttr(
      "function_type",
      TypeAttr::get(graphBuilder.getFunctionType(
          rule.getBody().front().getArgumentTypes(),
          rule.getFunctionType().getResults())));

  for (ReadOp hr : plan.headOutputReads) {
    hr.getValue().replaceAllUsesWith(capturedHead);
    hr.erase();
  }

  // 3. If `clearIf` exists, replace `s0..s_{N-1} = 0` with `ring_head = 0; ring_tail = 0`.
  if (plan.clearIf) {
    IfOp clearIf = plan.clearIf;
    Block &clearBlk = clearIf.getThenBody().front();
    OpBuilder clearBuilder(clearBlk.getTerminator());
    Value zHead = makeBitsConst4(clearBuilder, loc, ptrType, ptrWidth, 0);
    makeOp(clearBuilder, loc, WriteOp::getOperationName(), {zHead}, {},
           {clearBuilder.getNamedAttr("state",
                                      FlatSymbolRefAttr::get(ringHeadSym))});
    Value zTail = makeBitsConst4(clearBuilder, loc, ptrType, ptrWidth, 0);
    makeOp(clearBuilder, loc, WriteOp::getOperationName(), {zTail}, {},
           {clearBuilder.getNamedAttr("state",
                                      FlatSymbolRefAttr::get(ringTailSym))});
    for (WriteOp w : plan.clearSlotWrites) {
      Value dead = w.getValue();
      w.erase();
      if (Operation *def = dead.getDefiningOp(); def && def->use_empty())
        def->erase();
    }
  }

  // 4. In `shiftBlock`, emit O(1) indexed row write on `push` + modulo-N pointer wrap on `push`/`pop`.
  OpBuilder shiftBuilder(plan.shiftSlotWrites.front());
  auto emitAdvancePtr = [&](OpBuilder &b, FlatSymbolRefAttr ptrSym,
                            Value currentPtr) {
    Value lastIdx = makeBitsConst4(b, loc, ptrType, ptrWidth, depth - 1);
    Value zeroIdx = makeBitsConst4(b, loc, ptrType, ptrWidth, 0);
    Value oneIdx = makeBitsConst4(b, loc, ptrType, ptrWidth, 1);
    Value atEnd =
        makeOp(b, loc, ac::BitsCompareOp::getOperationName(),
               {currentPtr, lastIdx}, {bitType},
               {b.getNamedAttr("predicate", b.getStringAttr("eq"))})
            ->getResult(0);
    Value plusOne =
        makeOp(b, loc, ac::BitsBinaryOp::getOperationName(),
               {currentPtr, oneIdx}, {ptrType},
               {b.getNamedAttr("opcode", b.getStringAttr("add"))})
            ->getResult(0);
    Value nextPtr =
        makeOp(b, loc, ac::BitsSelectOp::getOperationName(),
               {atEnd, zeroIdx, plusOne}, {ptrType})
            ->getResult(0);
    makeOp(b, loc, WriteOp::getOperationName(), {nextPtr}, {},
           {b.getNamedAttr("state", ptrSym)});
  };

  // `if push: ring_mem[ring_tail] = in_data; ring_tail = next(ring_tail)`
  {
    OperationState pushBranch(loc, IfOp::getOperationName());
    pushBranch.addOperands(plan.pushVal);
    pushBranch.addRegion();
    pushBranch.addRegion();
    auto *pushIf = shiftBuilder.create(pushBranch);
    {
      auto *thenBlk = new Block();
      pushIf->getRegion(0).push_back(thenBlk);
      OpBuilder tb = OpBuilder::atBlockEnd(thenBlk);
      Value curTail =
          makeOp(tb, loc, ReadOp::getOperationName(), {}, {ptrType},
                 {tb.getNamedAttr("state", FlatSymbolRefAttr::get(ringTailSym))})
              ->getResult(0);
      Value writeIdx = curTail;
      if ((uint64_t{1} << ptrWidth) > depth) {
        // Non-power-of-2 depth: explicit bound clamp with 2-state BitsConstantOp
        // lets verifySourceIndex prove [0, depth) statically via ConstantRange.
        Value lim = makeBitsConst2(tb, loc, module, ptrType, depth);
        Value z = makeBitsConst2(tb, loc, module, ptrType, 0);
        Value inB =
            makeOp(tb, loc, ac::BitsCompareOp::getOperationName(),
                   {curTail, lim}, {bitType},
                   {tb.getNamedAttr("predicate", tb.getStringAttr("ult"))})
                ->getResult(0);
        writeIdx = makeOp(tb, loc, ac::BitsSelectOp::getOperationName(),
                          {inB, curTail, z}, {ptrType})
                       ->getResult(0);
      }
      makeOp(tb, loc, WriteOp::getOperationName(), {plan.inDataVal, writeIdx},
             {},
             {tb.getNamedAttr("state", FlatSymbolRefAttr::get(ringMemSym))});
      emitAdvancePtr(tb, FlatSymbolRefAttr::get(ringTailSym), curTail);
      makeOp(tb, loc, YieldOp::getOperationName());
    }
    {
      auto *elseBlk = new Block();
      pushIf->getRegion(1).push_back(elseBlk);
      OpBuilder eb = OpBuilder::atBlockEnd(elseBlk);
      makeOp(eb, loc, YieldOp::getOperationName());
    }
  }

  // `if pop: ring_head = next(ring_head)`
  {
    OperationState popBranch(loc, IfOp::getOperationName());
    popBranch.addOperands(plan.popVal);
    popBranch.addRegion();
    popBranch.addRegion();
    auto *popIf = shiftBuilder.create(popBranch);
    {
      auto *thenBlk = new Block();
      popIf->getRegion(0).push_back(thenBlk);
      OpBuilder tb = OpBuilder::atBlockEnd(thenBlk);
      Value curHead =
          makeOp(tb, loc, ReadOp::getOperationName(), {}, {ptrType},
                 {tb.getNamedAttr("state", FlatSymbolRefAttr::get(ringHeadSym))})
              ->getResult(0);
      emitAdvancePtr(tb, FlatSymbolRefAttr::get(ringHeadSym), curHead);
      makeOp(tb, loc, YieldOp::getOperationName());
    }
    {
      auto *elseBlk = new Block();
      popIf->getRegion(1).push_back(elseBlk);
      OpBuilder eb = OpBuilder::atBlockEnd(elseBlk);
      makeOp(eb, loc, YieldOp::getOperationName());
    }
  }

  // 5. Erase old slot writes, prune dead combinational shift cone & slot reads, and erase slotVars.
  for (WriteOp w : plan.shiftSlotWrites)
    w.erase();

  bool erasedDead = true;
  while (erasedDead) {
    erasedDead = false;
    for (Operation &op :
         llvm::make_early_inc_range(plan.shiftBlock->without_terminator())) {
      if ((isa<ReadOp>(op) || isMemoryEffectFree(&op)) && op.use_empty()) {
        op.erase();
        erasedDead = true;
      }
    }
  }

  llvm::DenseSet<StringRef> slotNames;
  for (VarOp sv : plan.slotVars)
    slotNames.insert(sv.getSymName());
  for (Operation &op :
       llvm::make_early_inc_range(module.getBody().front().without_terminator())) {
    if (auto r = dyn_cast<ReadOp>(op))
      if (slotNames.contains(r.getStateAttr().getValue()) &&
          r.getValue().use_empty())
        r.erase();
  }
  for (VarOp sv : plan.slotVars) {
    Value oldInit = sv.getInitial();
    sv.erase();
    if (Operation *def = oldInit.getDefiningOp(); def && def->use_empty())
      def->erase();
  }
}

} // namespace

bool applyVerifiedStatefulRewrites(mlir::ModuleOp package,
                                   const StructuredProgram &program,
                                   StatefulRewriteOptions options) {
  RootOp root = program.root;
  if (root.getKind() != "module")
    return false;

  ac::HardwareAnalysis hardware(package);
  bool anyChanged = false;

  // Phase 1: R4 MaskIsolatedUnresetTable across all clocked module definitions.
  for (const auto &definition : program.definitions) {
    ModuleOp module = definition.module;
    if (isRewriteForbiddenByContract(module) || !definition.clocked ||
        !definition.incomingStates.empty())
      continue;
    const auto &clocked = *definition.clocked;
    if (!clocked.methods.empty() || !clocked.boundVariables.empty())
      continue;

    SmallVector<R4Plan, 2> r4Plans;
    for (VarOp var : clocked.variables) {
      if (var.getResetValue() || var->hasAttr("reset_kind"))
        continue;
      auto tblType = dyn_cast<ac::TableType>(var.getInitial().getType());
      if (!tblType || tblType.getShape().size() != 1 ||
          !isAllZeroConstant(var.getInitial()))
        continue;
      auto nSlots = hardware.getTableSize(tblType, {}, var);
      auto elemW =
          hardware.getPackedWidth(tblType.getElementType(), {}, var);
      if (failed(nSlots) || failed(elemW) || *nSlots < 4 ||
          (*nSlots) * (*elemW) < 64)
        continue;
      if (auto plan =
              tryMatchR4ForTable(module, definition, var, *nSlots, hardware))
        r4Plans.push_back(std::move(*plan));
    }
    if (!r4Plans.empty() && applyR4Plans(module, r4Plans, hardware))
      anyChanged = true;
  }

  // Phase 2: R2 ShiftToRingFifo on clocked definitions without R4 changes.
  for (const auto &definition : program.definitions) {
    if (auto r2Plan = tryMatchR2ForModule(definition, hardware, options)) {
      applyR2Plan(*r2Plan);
      anyChanged = true;
    }
  }

  return anyChanged;
}

} // namespace acir::gfir
