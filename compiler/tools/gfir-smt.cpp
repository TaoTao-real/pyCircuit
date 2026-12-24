// Structured GFIR symbolic exporter: single-transaction QF_BV / QF_ABV (native
// Table arrays), optional --four-state (exact gfsim::FourState v/k/z planes),
// optional --modular FIFO cut-points, and canonical Merkle subgraph digests.
#include "pycircuit/Dialect/ACIR/ACIRDialect.h"
#include "pycircuit/Dialect/GFIR/GFIRDialect.h"
#include "pycircuit/Dialect/GFIR/StructuredProgram.h"
#include "mlir/IR/Verifier.h"
#include "mlir/Parser/Parser.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/MathExtras.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/raw_ostream.h"
#include <algorithm>
#include <map>
#include <set>

using namespace mlir;
namespace ac = acir::ac;
namespace gf = acir::gfir;
namespace json = llvm::json;

namespace {

std::string sha256Hex(StringRef bytes) {
  llvm::SHA256 hash;
  hash.update(bytes);
  return llvm::toHex(hash.final(), /*LowerCase=*/true);
}

std::string bvZeros(uint64_t width) {
  return "#b" + std::string(width, '0');
}

std::string bvOnes(uint64_t width) {
  return "#b" + std::string(width, '1');
}

std::string bvFromU64(uint64_t value, unsigned width) {
  llvm::APInt bits(width, value);
  llvm::SmallString<64> raw;
  bits.toStringUnsigned(raw, /*Radix=*/2);
  std::string padded(width > raw.size() ? width - raw.size() : 0, '0');
  padded += raw.str();
  return "#b" + padded;
}

struct PatternPlanes {
  std::string v, k, z;
  bool fullyKnown = true;
};

PatternPlanes decodePattern4(StringRef pattern) {
  PatternPlanes planes;
  planes.v.reserve(pattern.size());
  planes.k.reserve(pattern.size());
  planes.z.reserve(pattern.size());
  for (char c : pattern) {
    if (c == '0') {
      planes.v.push_back('0');
      planes.k.push_back('1');
      planes.z.push_back('0');
    } else if (c == '1') {
      planes.v.push_back('1');
      planes.k.push_back('1');
      planes.z.push_back('0');
    } else if (c == 'z') {
      planes.v.push_back('0');
      planes.k.push_back('0');
      planes.z.push_back('1');
      planes.fullyKnown = false;
    } else {
      planes.v.push_back('0');
      planes.k.push_back('0');
      planes.z.push_back('0');
      planes.fullyKnown = false;
    }
  }
  return planes;
}

struct StepGraph {
  bool fourState = false;
  bool modular = false;
  std::string subgraphDigest;
  json::Object nodes, tables, init, next, outputs, stateGroups, coneDigests,
      transitiveConeDigests;
  json::Array order, accesses, fifos, payloadOnlyInputs, bitSliceSymmetricInputs;

  void node(StringRef id, StringRef opcode, uint64_t width,
            ArrayRef<std::string> args = {}, json::Object attrs = {}) {
    attrs["op"] = opcode.str();
    attrs["width"] = width;
    attrs["args"] = json::Array(args);
    nodes[id.str()] = std::move(attrs);
  }

  llvm::Error write(StringRef path) {
    return llvm::writeToOutput(path, [&](llvm::raw_ostream &os) {
      json::Object obj;
      obj["four_state"] = fourState;
      obj["modular"] = modular;
      obj["subgraph_digest"] = subgraphDigest;
      obj["cone_digests"] = std::move(coneDigests);
      obj["transitive_cone_digests"] = std::move(transitiveConeDigests);
      obj["nodes"] = std::move(nodes);
      obj["tables"] = std::move(tables);
      obj["fifos"] = std::move(fifos);
      obj["init"] = std::move(init);
      obj["next"] = std::move(next);
      obj["outputs"] = std::move(outputs);
      obj["order"] = std::move(order);
      obj["accesses"] = std::move(accesses);
      obj["state_groups"] = std::move(stateGroups);
      obj["payload_only_inputs"] = std::move(payloadOnlyInputs);
      obj["bit_slice_symmetric_inputs"] = std::move(bitSliceSymmetricInputs);
      os << json::Value(std::move(obj)) << '\n';
      return llvm::Error::success();
    });
  }
};

struct SelectEdge {
  std::string result, onTrue, onFalse;
};

struct BitwiseEdge {
  std::string result;
  SmallVector<std::string, 3> dataOperands;
};

struct TableMeta {
  std::string name;
  uint64_t size = 0;
  unsigned indexWidth = 0;
  uint64_t elementWidth = 0;
};

class StepEmitter {
  ac::HardwareAnalysis hardware;
  llvm::raw_ostream &out;
  StepGraph *graph;
  bool fourState = false;
  bool modular = false;
  bool verifyTwoState = false;
  bool hasTables = false;
  std::string bodyText;
  llvm::raw_string_ostream body;

  DenseMap<Value, std::string> terms;
  DenseMap<Value, uint64_t> termWidths;
  SmallVector<std::pair<std::string, uint64_t>> fifoCutWidths;
  SmallVector<uint64_t> stateWidths;
  llvm::StringMap<TableMeta> stateTables;
  llvm::StringMap<std::string> termDigests;
  llvm::StringSet<> staticallyKnownTerms;
  SmallVector<std::string> inputNames, stateNames, committed, candidate;
  SmallVector<bool> stateIsTable;
  SmallVector<SelectEdge> selectEdges;
  SmallVector<BitwiseEdge> bitwiseEdges;
  llvm::StringSet<> interpretedTerms;
  llvm::StringSet<> crossBitTerms;
  unsigned serial = 0;

  static bool simple(StringRef name) {
    return !name.empty() && llvm::all_of(name, [](char c) {
      return llvm::isAlnum(c) || c == '_';
    });
  }

  static std::optional<std::pair<std::string, uint64_t>>
  indexedTemplate(StringRef name) {
    size_t start = 0;
    while (start < name.size() && !llvm::isDigit(name[start]))
      ++start;
    if (start == 0 || start == name.size())
      return std::nullopt;
    size_t end = start;
    while (end < name.size() && llvm::isDigit(name[end]))
      ++end;
    uint64_t ordinal = 0;
    if (name.slice(start, end).getAsInteger(10, ordinal))
      return std::nullopt;
    std::string pattern =
        (name.take_front(start) + "*" + name.drop_front(end)).str();
    return std::make_pair(std::move(pattern), ordinal);
  }

  void recordLeafDigest(StringRef term, StringRef kind, uint64_t width,
                        StringRef extra = "") {
    std::string seed =
        ("leaf:" + kind + ":" + term + ":" + std::to_string(width) + ":" + extra)
            .str();
    termDigests[term] = sha256Hex(seed);
  }

  void recordOpDigest(StringRef term, StringRef opcode, uint64_t width,
                      ArrayRef<std::string> args, StringRef extra = "") {
    std::string seed =
        ("op:" + opcode + ":" + std::to_string(width) + ":" + extra).str();
    for (const std::string &arg : args) {
      seed += ":";
      auto found = termDigests.find(arg);
      seed += (found != termDigests.end()) ? found->second : arg;
    }
    termDigests[term] = sha256Hex(seed);
  }

  void populateMetadata(const llvm::StringMap<std::string> &outputMap) {
    std::map<std::string, std::string> cones;
    for (auto [index, nextTerm] : llvm::enumerate(candidate)) {
      std::string stateKey = "state:" + stateNames[index];
      auto found = termDigests.find(nextTerm);
      cones[stateKey] =
          (found != termDigests.end()) ? found->second : sha256Hex(nextTerm);
    }
    for (const auto &entry : outputMap) {
      std::string outKey = ("output:" + entry.getKey()).str();
      auto found = termDigests.find(entry.getValue());
      cones[outKey] = (found != termDigests.end()) ? found->second
                                                   : sha256Hex(entry.getValue());
    }
    std::string rootSeed = fourState ? "mode:4state" : "mode:2state";
    for (const auto &[k, digest] : cones) {
      rootSeed += "|" + k + "=" + digest;
      if (graph)
        graph->coneDigests[k] = digest;
    }
    if (!graph)
      return;
    graph->subgraphDigest = sha256Hex(rootSeed);

    // Compute cross-cycle transitive state-closure digests so upstream next-state
    // or initializer changes invalidate downstream cached rewrite receipts.
    llvm::StringMap<SmallVector<std::string, 4>> nodeArgsMap;
    for (const auto &kv : graph->nodes) {
      if (const auto *nObj = kv.second.getAsObject()) {
        if (const auto *aArr = nObj->getArray("args")) {
          for (const auto &aVal : *aArr)
            if (auto aStr = aVal.getAsString())
              nodeArgsMap[kv.first].push_back(aStr->str());
        }
      }
    }
    llvm::StringMap<unsigned> committedToSlot;
    for (auto [idx, comm] : llvm::enumerate(committed))
      committedToSlot[comm] = idx;

    auto computeTransitive = [&](StringRef key, StringRef rootTerm) {
      llvm::StringSet<> visitedTerms;
      std::set<std::string> closureStates;
      SmallVector<std::string, 16> worklist{rootTerm.str()};
      while (!worklist.empty()) {
        std::string curr = worklist.pop_back_val();
        if (!visitedTerms.insert(curr).second)
          continue;
        auto slotIt = committedToSlot.find(curr);
        if (slotIt != committedToSlot.end()) {
          unsigned sIdx = slotIt->second;
          closureStates.insert(stateNames[sIdx]);
          worklist.push_back(candidate[sIdx]);
        }
        auto argIt = nodeArgsMap.find(curr);
        if (argIt != nodeArgsMap.end())
          for (const std::string &dep : argIt->second)
            worklist.push_back(dep);
      }
      std::string seed = (fourState ? "tmode:4state|" : "tmode:2state|");
      auto rootFound = cones.find(key.str());
      seed += key.str() + "=" +
              (rootFound != cones.end() ? rootFound->second
                                        : sha256Hex(rootTerm));
      for (const std::string &st : closureStates) {
        std::string stKey = "state:" + st;
        auto stCone = cones.find(stKey);
        auto commFound = termDigests.find("q_" + st);
        seed += "|dep:" + st + ":" +
                (commFound != termDigests.end() ? commFound->second : "") +
                ":" + (stCone != cones.end() ? stCone->second : "");
      }
      graph->transitiveConeDigests[key.str()] = sha256Hex(seed);
    };
    for (auto [index, nextTerm] : llvm::enumerate(candidate))
      computeTransitive("state:" + stateNames[index], nextTerm);
    for (const auto &entry : outputMap)
      computeTransitive(("output:" + entry.getKey()).str(), entry.getValue());

    std::map<std::string, SmallVector<std::pair<uint64_t, std::string>>> groups;
    for (const std::string &varName : stateNames) {
      if (auto indexed = indexedTemplate(varName))
        groups[indexed->first].emplace_back(indexed->second, varName);
    }
    for (auto &[pattern, members] : groups) {
      if (members.size() < 2)
        continue;
      llvm::sort(members);
      json::Array arr;
      for (const auto &entry : members)
        arr.emplace_back(entry.second);
      graph->stateGroups[pattern] = std::move(arr);
    }

    bool changed = true;
    while (changed) {
      changed = false;
      for (const auto &edge : selectEdges) {
        if (!interpretedTerms.contains(edge.result))
          continue;
        changed |= interpretedTerms.insert(edge.onTrue).second;
        changed |= interpretedTerms.insert(edge.onFalse).second;
      }
      for (auto [index, nextTerm] : llvm::enumerate(candidate)) {
        if (interpretedTerms.contains(committed[index]))
          changed |= interpretedTerms.insert(nextTerm).second;
      }
    }

    changed = true;
    while (changed) {
      changed = false;
      for (const auto &edge : bitwiseEdges) {
        if (!crossBitTerms.contains(edge.result))
          continue;
        for (const std::string &opnd : edge.dataOperands)
          changed |= crossBitTerms.insert(opnd).second;
      }
      for (auto [index, nextTerm] : llvm::enumerate(candidate)) {
        if (crossBitTerms.contains(committed[index]))
          changed |= crossBitTerms.insert(nextTerm).second;
      }
    }

    SmallVector<std::string> payloadInputs, sliceInputs;
    for (const std::string &inName : inputNames) {
      if (!interpretedTerms.contains("i_" + inName))
        payloadInputs.push_back(inName);
      if (!crossBitTerms.contains("i_" + inName))
        sliceInputs.push_back(inName);
    }
    llvm::sort(payloadInputs);
    llvm::sort(sliceInputs);
    for (const std::string &inName : payloadInputs)
      graph->payloadOnlyInputs.emplace_back(inName);
    for (const std::string &inName : sliceInputs)
      graph->bitSliceSymmetricInputs.emplace_back(inName);
  }

  void declareScalar(StringRef name, uint64_t width, bool constrainFourState) {
    if (!fourState) {
      body << "(declare-fun " << name << " () (_ BitVec " << width << "))\n";
      return;
    }
    for (StringRef plane : {"_v", "_k", "_z"})
      body << "(declare-fun " << name << plane << " () (_ BitVec " << width
           << "))\n";
    if (constrainFourState)
      body << "(assert (= (bvand " << name << "_k " << name << "_z) "
           << bvZeros(width) << "))\n";
  }

  void declareTable(StringRef name, const TableMeta &meta) {
    if (!fourState) {
      body << "(declare-fun " << name << " () (Array (_ BitVec "
           << meta.indexWidth << ") (_ BitVec " << meta.elementWidth << ")))\n";
      return;
    }
    for (StringRef plane : {"_v", "_k", "_z"})
      body << "(declare-fun " << name << plane << " () (Array (_ BitVec "
           << meta.indexWidth << ") (_ BitVec " << meta.elementWidth << ")))\n";
  }

  void definePlane(StringRef name, StringRef suffix, uint64_t width,
                   StringRef expr) {
    body << "(define-fun " << name << suffix << " () (_ BitVec " << width
         << ") " << expr << ")\n";
  }

  void equationScalar(StringRef lhs, StringRef rhsTerm) {
    if (!fourState) {
      body << "(assert (= " << lhs << " " << rhsTerm << "))\n";
      return;
    }
    for (StringRef plane : {"_v", "_k", "_z"})
      body << "(assert (= " << lhs << plane << " " << rhsTerm << plane
           << "))\n";
  }

  std::string resizeIndexExpr(StringRef idxTerm, uint64_t fromWidth,
                              unsigned targetWidth) {
    if (fromWidth == targetWidth)
      return idxTerm.str();
    if (fromWidth > targetWidth)
      return "((_ extract " + std::to_string(targetWidth - 1) + " 0) " +
             idxTerm.str() + ")";
    return "((_ zero_extend " + std::to_string(targetWidth - fromWidth) + ") " +
           idxTerm.str() + ")";
  }

  // Normalize unsigned shift count to targetWidth with saturation at 2^W - 1 >= W
  // when high bits above targetWidth are non-zero (matching gfsim::boundedShift).
  std::string normalizeShiftAmountExpr(StringRef amtTerm, uint64_t amtWidth,
                                       uint64_t targetWidth) {
    if (amtWidth == targetWidth)
      return amtTerm.str();
    if (amtWidth < targetWidth)
      return "((_ zero_extend " + std::to_string(targetWidth - amtWidth) +
             ") " + amtTerm.str() + ")";
    std::string hiBits =
        "((_ extract " + std::to_string(amtWidth - 1) + " " +
        std::to_string(targetWidth) + ") " + amtTerm.str() + ")";
    std::string loBits =
        "((_ extract " + std::to_string(targetWidth - 1) + " 0) " +
        amtTerm.str() + ")";
    return "(ite (distinct " + hiBits + " " +
           bvZeros(amtWidth - targetWidth) + ") " + bvOnes(targetWidth) +
           " " + loBits + ")";
  }

  LogicalResult computeFourState(Operation &op, uint64_t width,
                                 ArrayRef<std::string> args, StringRef name,
                                 StringRef &opcode, json::Object &attrs,
                                 bool &marksAllInterpreted,
                                 bool &isBitwiseHomomorphic) {
    std::string vExpr, kExpr, zExpr = bvZeros(width);
    bool knownOut = false;
    if (auto constant = dyn_cast<ac::BitsConstant4Op>(op)) {
      StringRef pattern = constant.getPattern();
      auto planes = decodePattern4(pattern);
      vExpr = "#b" + planes.v;
      kExpr = "#b" + planes.k;
      zExpr = "#b" + planes.z;
      knownOut = planes.fullyKnown;
      opcode = "const";
      attrs["bits"] = pattern.str();
      isBitwiseHomomorphic = true;
    } else if (auto constant = dyn_cast<ac::BitsConstantOp>(op)) {
      auto value = hardware.evaluateStatic(constant.getValue(), {}, &op);
      if (failed(value))
        return failure();
      auto integer = dyn_cast<ac::MathIntAttr>(*value);
      if (!integer)
        return op.emitOpError("SMT requires a static integer bits constant");
      llvm::APSInt parsed(integer.getCanonicalValue());
      if (parsed.isNegative() || parsed.getActiveBits() > width)
        return op.emitOpError("SMT bits constant exceeds result width");
      llvm::APInt bits = parsed.zextOrTrunc(width);
      llvm::SmallString<64> raw;
      bits.toStringUnsigned(raw, /*Radix=*/2);
      std::string padded(width - raw.size(), '0');
      padded += raw.str();
      vExpr = "#b" + padded;
      kExpr = bvOnes(width);
      knownOut = true;
      opcode = "const";
      attrs["bits"] = padded;
      isBitwiseHomomorphic = true;
    } else if (auto unary = dyn_cast<ac::BitsUnaryOp>(op)) {
      if (unary.getOpcode() != "not")
        return op.emitOpError("unsupported SMT unary operation");
      vExpr = "(bvnot " + args[0] + "_v)";
      kExpr = args[0] + "_k";
      knownOut = staticallyKnownTerms.contains(args[0]);
      opcode = "not";
      isBitwiseHomomorphic = true;
    } else if (auto binary = dyn_cast<ac::BitsBinaryOp>(op)) {
      StringRef code = binary.getOpcode();
      opcode = code;
      bool bothKnown = staticallyKnownTerms.contains(args[0]) &&
                       staticallyKnownTerms.contains(args[1]);
      if (code == "and") {
        vExpr = "(bvand " + args[0] + "_v " + args[1] + "_v)";
        std::string z0 = "(bvor (bvand " + args[0] + "_k (bvnot " + args[0] +
                         "_v)) (bvand " + args[1] + "_k (bvnot " + args[1] +
                         "_v)))";
        std::string o1 = "(bvand (bvand " + args[0] + "_k " + args[0] +
                         "_v) (bvand " + args[1] + "_k " + args[1] + "_v))";
        kExpr = "(bvor " + z0 + " " + o1 + ")";
        knownOut = bothKnown;
        isBitwiseHomomorphic = true;
      } else if (code == "or") {
        vExpr = "(bvor " + args[0] + "_v " + args[1] + "_v)";
        std::string o1 = "(bvor (bvand " + args[0] + "_k " + args[0] +
                         "_v) (bvand " + args[1] + "_k " + args[1] + "_v))";
        std::string z0 = "(bvand (bvand " + args[0] + "_k (bvnot " + args[0] +
                         "_v)) (bvand " + args[1] + "_k (bvnot " + args[1] +
                         "_v)))";
        kExpr = "(bvor " + z0 + " " + o1 + ")";
        knownOut = bothKnown;
        isBitwiseHomomorphic = true;
      } else if (code == "xor") {
        vExpr = "(bvxor " + args[0] + "_v " + args[1] + "_v)";
        kExpr = "(bvand " + args[0] + "_k " + args[1] + "_k)";
        knownOut = bothKnown;
        isBitwiseHomomorphic = true;
      } else if (code == "add" || code == "sub" || code == "mul") {
        auto lhsW = hardware.getPackedWidth(op.getOperand(0).getType(), {}, &op);
        if (failed(lhsW))
          return failure();
        std::string allK = "(= (bvand " + args[0] + "_k " + args[1] + "_k) " +
                           bvOnes(*lhsW) + ")";
        vExpr = "(ite " + allK + " (bv" + code.str() + " " + args[0] + "_v " +
                args[1] + "_v) " + bvZeros(width) + ")";
        kExpr = "(ite " + allK + " " + bvOnes(width) + " " + bvZeros(width) +
                ")";
        knownOut = bothKnown;
      } else if (code == "shl" || code == "lshr" || code == "ashr") {
        // Exact gfsim::FourState shift semantics (include/gfsim/four_state.h):
        // only shift amount must be fully known; partial X/Z bits in lhs shift
        // along with value, while shl/lshr fill vacated positions with known 0.
        auto rhsW = hardware.getPackedWidth(op.getOperand(1).getType(), {}, &op);
        if (failed(rhsW))
          return failure();
        std::string amtK = "(= " + args[1] + "_k " + bvOnes(*rhsW) + ")";
        std::string cnt =
            normalizeShiftAmountExpr(args[1] + "_v", *rhsW, width);
        std::string bvOp = "bv" + code.str();
        vExpr = "(ite " + amtK + " (" + bvOp + " " + args[0] + "_v " + cnt +
                ") " + bvZeros(width) + ")";
        if (code == "ashr") {
          kExpr = "(ite " + amtK + " (bvashr " + args[0] + "_k " + cnt + ") " +
                  bvZeros(width) + ")";
        } else {
          std::string fill =
              "(bvnot (" + bvOp + " " + bvOnes(width) + " " + cnt + "))";
          kExpr = "(ite " + amtK + " (bvor (" + bvOp + " " + args[0] + "_k " +
                  cnt + ") " + fill + ") " + bvZeros(width) + ")";
        }
        zExpr = "(ite " + amtK + " (" + bvOp + " " + args[0] + "_z " + cnt +
                ") " + bvZeros(width) + ")";
        knownOut = bothKnown;
      } else {
        return op.emitOpError("unsupported SMT binary operation");
      }
    } else if (auto cmp = dyn_cast<ac::BitsCompareOp>(op)) {
      StringRef pred = cmp.getPredicate();
      opcode = pred;
      auto opW = hardware.getPackedWidth(cmp.getLhs().getType(), {}, &op);
      if (failed(opW))
        return failure();
      if (pred == "case_eq") {
        std::string eqPlanes =
            "(and (= " + args[0] + "_k " + args[1] + "_k) (= " + args[0] +
            "_z " + args[1] + "_z) (= (bvand (bvxor " + args[0] + "_v " +
            args[1] + "_v) " + args[0] + "_k) " + bvZeros(*opW) + "))";
        vExpr = "(ite " + eqPlanes + " #b1 #b0)";
        kExpr = "#b1";
        knownOut = true;
      } else if (pred == "eq" || pred == "ne") {
        std::string diff =
            "(distinct (bvand (bvxor " + args[0] + "_v " + args[1] +
            "_v) (bvand " + args[0] + "_k " + args[1] + "_k)) " +
            bvZeros(*opW) + ")";
        std::string fullK = "(= (bvand " + args[0] + "_k " + args[1] + "_k) " +
                            bvOnes(*opW) + ")";
        std::string onDiff = pred == "ne" ? "#b1" : "#b0";
        std::string onEq = pred == "eq" ? "#b1" : "#b0";
        vExpr = "(ite " + diff + " " + onDiff + " (ite " + fullK + " " + onEq +
                " #b0))";
        kExpr = "(ite (or " + diff + " " + fullK + ") #b1 #b0)";
        knownOut = staticallyKnownTerms.contains(args[0]) &&
                   staticallyKnownTerms.contains(args[1]);
      } else if (pred == "ult" || pred == "ule" || pred == "ugt" ||
                 pred == "uge" || pred == "slt" || pred == "sle" ||
                 pred == "sgt" || pred == "sge") {
        std::string fullK = "(= (bvand " + args[0] + "_k " + args[1] + "_k) " +
                            bvOnes(*opW) + ")";
        vExpr = "(ite " + fullK + " (ite (bv" + pred.str() + " " + args[0] +
                "_v " + args[1] + "_v) #b1 #b0) #b0)";
        kExpr = "(ite " + fullK + " #b1 #b0)";
        knownOut = staticallyKnownTerms.contains(args[0]) &&
                   staticallyKnownTerms.contains(args[1]);
      } else {
        return op.emitOpError("unsupported SMT comparison");
      }
    } else if (isa<ac::BitsSelectOp>(op)) {
      opcode = "select";
      marksAllInterpreted = false;
      isBitwiseHomomorphic = true;
      std::string cKnown = "(= " + args[0] + "_k #b1)";
      std::string cTrue = "(= " + args[0] + "_v #b1)";
      std::string commonK = "(bvand (bvand " + args[1] + "_k " + args[2] +
                            "_k) (bvnot (bvxor " + args[1] + "_v " + args[2] +
                            "_v)))";
      std::string commonZ = "(bvand " + args[1] + "_z " + args[2] + "_z)";
      vExpr = "(ite " + cKnown + " (ite " + cTrue + " " + args[1] + "_v " +
              args[2] + "_v) " + args[1] + "_v)";
      kExpr = "(ite " + cKnown + " (ite " + cTrue + " " + args[1] + "_k " +
              args[2] + "_k) " + commonK + ")";
      zExpr = "(ite " + cKnown + " (ite " + cTrue + " " + args[1] + "_z " +
              args[2] + "_z) " + commonZ + ")";
      knownOut = staticallyKnownTerms.contains(args[0]) &&
                 staticallyKnownTerms.contains(args[1]) &&
                 staticallyKnownTerms.contains(args[2]);
    } else if (isa<ac::BitsConcatOp>(op)) {
      opcode = "concat";
      vExpr = args.front() + "_v";
      kExpr = args.front() + "_k";
      zExpr = args.front() + "_z";
      knownOut = staticallyKnownTerms.contains(args.front());
      for (const auto &arg : llvm::drop_begin(args)) {
        vExpr = "(concat " + vExpr + " " + arg + "_v)";
        kExpr = "(concat " + kExpr + " " + arg + "_k)";
        zExpr = "(concat " + zExpr + " " + arg + "_z)";
        knownOut &= staticallyKnownTerms.contains(arg);
      }
    } else if (auto extract = dyn_cast<ac::BitsExtractOp>(op)) {
      auto value = hardware.evaluateStatic(extract.getLow(), {}, &op);
      if (failed(value))
        return failure();
      auto low = ac::detail::naturalHardwareStatic(*value, &op, false);
      if (failed(low))
        return failure();
      std::string slice = "(_ extract " + std::to_string(*low + width - 1) +
                          " " + std::to_string(*low) + ") ";
      vExpr = "(" + slice + args[0] + "_v)";
      kExpr = "(" + slice + args[0] + "_k)";
      zExpr = "(" + slice + args[0] + "_z)";
      knownOut = staticallyKnownTerms.contains(args[0]);
      opcode = "extract";
      attrs["low"] = *low;
    } else if (auto resize = dyn_cast<ac::BitsResizeOp>(op)) {
      opcode = "resize";
      attrs["mode"] = resize.getMode().str();
      auto from = hardware.getPackedWidth(resize.getInput().getType(), {}, &op);
      if (failed(from))
        return failure();
      if (resize.getMode() == "trunc") {
        std::string slice =
            "(_ extract " + std::to_string(width - 1) + " 0) ";
        vExpr = "(" + slice + args[0] + "_v)";
        kExpr = "(" + slice + args[0] + "_k)";
        zExpr = "(" + slice + args[0] + "_z)";
      } else if (resize.getMode() == "sext") {
        std::string ext =
            "(_ sign_extend " + std::to_string(width - *from) + ") ";
        vExpr = "(" + ext + args[0] + "_v)";
        kExpr = "(" + ext + args[0] + "_k)";
        zExpr = "(" + ext + args[0] + "_z)";
      } else {
        uint64_t pad = width - *from;
        std::string ext = "(_ zero_extend " + std::to_string(pad) + ") ";
        vExpr = "(" + ext + args[0] + "_v)";
        kExpr = "(concat " + bvOnes(pad) + " " + args[0] + "_k)";
        zExpr = "(" + ext + args[0] + "_z)";
      }
      knownOut = staticallyKnownTerms.contains(args[0]);
    } else if (auto tblRead = dyn_cast<ac::TableReadOp>(op)) {
      auto tblIt = stateTables.find(args[0]);
      if (tblIt == stateTables.end())
        return op.emitOpError("table.read requires a tracked SMT Table");
      auto idxW =
          hardware.getPackedWidth(tblRead.getIndex().getType(), {}, &op);
      if (failed(idxW))
        return failure();
      std::string normIdx =
          resizeIndexExpr(args[1] + "_v", *idxW, tblIt->second.indexWidth);
      unsigned cmpW = std::max<unsigned>(*idxW, tblIt->second.indexWidth + 1);
      std::string cmpIdx = resizeIndexExpr(args[1] + "_v", *idxW, cmpW);
      std::string bound = bvFromU64(tblIt->second.size, cmpW);
      std::string okRead = "(and (= " + args[1] + "_k " + bvOnes(*idxW) +
                           ") (bvult " + cmpIdx + " " + bound + "))";
      std::string rawV = "(select " + args[0] + "_v " + normIdx + ")";
      std::string rawK = "(select " + args[0] + "_k " + normIdx + ")";
      std::string rawZ =
          "(bvand (select " + args[0] + "_z " + normIdx + ") (bvnot " + rawK + "))";
      vExpr = "(ite " + okRead + " " + rawV + " " + bvZeros(width) + ")";
      kExpr = "(ite " + okRead + " " + rawK + " " + bvZeros(width) + ")";
      zExpr = "(ite " + okRead + " " + rawZ + " " + bvZeros(width) + ")";
      opcode = "table_read";
      marksAllInterpreted = false;
      interpretedTerms.insert(args[1]);
      crossBitTerms.insert(args[1]);
    } else {
      return op.emitOpError("unsupported four-state SMT expression");
    }

    definePlane(name, "_v", width, vExpr);
    definePlane(name, "_k", width, kExpr);
    definePlane(name, "_z", width, zExpr);
    if (knownOut)
      staticallyKnownTerms.insert(name);
    attrs["statically_known"] = knownOut;
    return success();
  }

  LogicalResult compute(Operation &op) {
    if (op.getNumResults() != 1 ||
        !isa<ac::BitsType>(op.getResult(0).getType()))
      return op.emitOpError("SMT requires a single scalar Bits value");
    Value result = op.getResult(0);
    auto width = hardware.getPackedWidth(result.getType(), {}, &op);
    if (failed(width))
      return failure();
    SmallVector<std::string> args;
    for (Value input : op.getOperands()) {
      auto found = terms.find(input);
      if (found == terms.end())
        return op.emitOpError("unavailable operand in SMT schedule");
      args.push_back(found->second);
    }
    std::string name = "v" + std::to_string(serial++);
    StringRef opcode;
    json::Object attrs;
    std::string digestExtra;
    bool marksAllArgsInterpreted = true;
    bool isBitwiseHomomorphic = false;

    if (fourState) {
      if (failed(computeFourState(op, *width, args, name, opcode, attrs,
                                  marksAllArgsInterpreted,
                                  isBitwiseHomomorphic)))
        return failure();
    } else {
      std::string expr;
      if (auto constant = dyn_cast<ac::BitsConstant4Op>(op)) {
        StringRef pattern = constant.getPattern();
        if (pattern.find_first_not_of("01") != StringRef::npos)
          return op.emitOpError("SMT does not abstract X/Z constants");
        expr = "#b" + pattern.str();
        opcode = "const";
        digestExtra = pattern.str();
        attrs["bits"] = pattern.str();
        staticallyKnownTerms.insert(name);
        isBitwiseHomomorphic = true;
      } else if (auto constant = dyn_cast<ac::BitsConstantOp>(op)) {
        auto value = hardware.evaluateStatic(constant.getValue(), {}, &op);
        if (failed(value))
          return failure();
        auto integer = dyn_cast<ac::MathIntAttr>(*value);
        if (!integer)
          return op.emitOpError("SMT requires a static integer bits constant");
        llvm::APSInt parsed(integer.getCanonicalValue());
        if (parsed.isNegative() || parsed.getActiveBits() > *width)
          return op.emitOpError("SMT bits constant exceeds result width");
        llvm::APInt bits = parsed.zextOrTrunc(*width);
        llvm::SmallString<64> raw;
        bits.toStringUnsigned(raw, /*Radix=*/2);
        std::string padded(*width - raw.size(), '0');
        padded += raw.str();
        expr = "#b" + padded;
        opcode = "const";
        digestExtra = padded;
        attrs["bits"] = padded;
        staticallyKnownTerms.insert(name);
        isBitwiseHomomorphic = true;
      } else if (auto unary = dyn_cast<ac::BitsUnaryOp>(op)) {
        if (unary.getOpcode() != "not")
          return op.emitOpError("unsupported SMT unary operation");
        expr = "(bvnot " + args[0] + ")";
        opcode = unary.getOpcode();
        isBitwiseHomomorphic = true;
      } else if (auto binary = dyn_cast<ac::BitsBinaryOp>(op)) {
        StringRef code = binary.getOpcode();
        if (code != "and" && code != "or" && code != "xor" && code != "add" &&
            code != "sub" && code != "mul" && code != "shl" && code != "lshr" &&
            code != "ashr")
          return op.emitOpError("unsupported SMT binary operation");
        std::string rhsExpr = args[1];
        if (code == "shl" || code == "lshr" || code == "ashr") {
          auto rhsW =
              hardware.getPackedWidth(op.getOperand(1).getType(), {}, &op);
          if (failed(rhsW))
            return failure();
          rhsExpr = normalizeShiftAmountExpr(args[1], *rhsW, *width);
        }
        expr = "(bv" + code.str() + " " + args[0] + " " + rhsExpr + ")";
        opcode = code;
        isBitwiseHomomorphic = (code == "and" || code == "or" || code == "xor");
      } else if (auto cmp = dyn_cast<ac::BitsCompareOp>(op)) {
        StringRef pred = cmp.getPredicate();
        std::string code;
        if (pred == "eq" || pred == "ne" || pred == "case_eq")
          code = pred == "ne" ? "distinct" : "=";
        else if (pred == "ult" || pred == "ule" || pred == "ugt" ||
                 pred == "uge" || pred == "slt" || pred == "sle" ||
                 pred == "sgt" || pred == "sge")
          code = "bv" + pred.str();
        else
          return op.emitOpError("unsupported SMT comparison");
        expr = "(ite (" + code + " " + args[0] + " " + args[1] + ") #b1 #b0)";
        opcode = pred;
      } else if (isa<ac::BitsSelectOp>(op)) {
        expr = "(ite (= " + args[0] + " #b1) " + args[1] + " " + args[2] + ")";
        opcode = "select";
        marksAllArgsInterpreted = false;
        isBitwiseHomomorphic = true;
      } else if (isa<ac::BitsConcatOp>(op)) {
        opcode = "concat";
        expr = args.front();
        for (const auto &arg : llvm::drop_begin(args))
          expr = "(concat " + expr + " " + arg + ")";
      } else if (auto extract = dyn_cast<ac::BitsExtractOp>(op)) {
        auto value = hardware.evaluateStatic(extract.getLow(), {}, &op);
        if (failed(value))
          return failure();
        auto low = ac::detail::naturalHardwareStatic(*value, &op, false);
        if (failed(low))
          return failure();
        expr = "((_ extract " + std::to_string(*low + *width - 1) + " " +
               std::to_string(*low) + ") " + args[0] + ")";
        opcode = "extract";
        digestExtra = std::to_string(*low);
        attrs["low"] = *low;
      } else if (auto resize = dyn_cast<ac::BitsResizeOp>(op)) {
        opcode = "resize";
        digestExtra = resize.getMode().str();
        attrs["mode"] = resize.getMode().str();
        auto from =
            hardware.getPackedWidth(resize.getInput().getType(), {}, &op);
        if (failed(from))
          return failure();
        if (resize.getMode() == "trunc") {
          expr = "((_ extract " + std::to_string(*width - 1) + " 0) " +
                 args[0] + ")";
        } else {
          std::string mode =
              resize.getMode() == "sext" ? "sign_extend" : "zero_extend";
          expr = "((_ " + mode + " " + std::to_string(*width - *from) + ") " +
                 args[0] + ")";
        }
      } else if (auto tblRead = dyn_cast<ac::TableReadOp>(op)) {
        auto tblIt = stateTables.find(args[0]);
        if (tblIt == stateTables.end())
          return op.emitOpError("table.read requires a tracked SMT Table");
        auto idxW =
            hardware.getPackedWidth(tblRead.getIndex().getType(), {}, &op);
        if (failed(idxW))
          return failure();
        std::string normIdx =
            resizeIndexExpr(args[1], *idxW, tblIt->second.indexWidth);
        expr = "(select " + args[0] + " " + normIdx + ")";
        opcode = "table_read";
        marksAllArgsInterpreted = false;
        interpretedTerms.insert(args[1]);
        crossBitTerms.insert(args[1]);
      } else {
        return op.emitOpError("unsupported SMT expression");
      }
      definePlane(name, "", *width, expr);
      attrs["statically_known"] = true;
    }

    terms[result] = name;
    termWidths[result] = *width;
    recordOpDigest(name, opcode, *width, args, digestExtra);

    if (marksAllArgsInterpreted) {
      for (const std::string &arg : args)
        interpretedTerms.insert(arg);
    } else if (opcode == "select") {
      interpretedTerms.insert(args[0]);
      selectEdges.push_back({name, args[1], args[2]});
    }

    if (isBitwiseHomomorphic) {
      if (opcode == "select") {
        crossBitTerms.insert(args[0]);
        bitwiseEdges.push_back({name, {args[1], args[2]}});
      } else if (!args.empty()) {
        BitwiseEdge bEdge{name, {}};
        for (const std::string &arg : args)
          bEdge.dataOperands.push_back(arg);
        bitwiseEdges.push_back(std::move(bEdge));
      }
    } else if (opcode != "table_read") {
      for (const std::string &arg : args)
        crossBitTerms.insert(arg);
    }

    if (graph) {
      graph->node(name, opcode, *width, args, std::move(attrs));
      graph->order.emplace_back(name);
    }
    return success();
  }

  LogicalResult transaction(const gf::StructuredClocked &plan) {
    const auto &rule = plan.rules.front();
    auto op = rule.operation;
    auto &bodyBlock = op.getBody().front();
    for (auto [arg, input] :
         llvm::zip_equal(bodyBlock.getArguments(), op.getCaptures())) {
      auto found = terms.find(input);
      if (found == terms.end())
        return op.emitOpError("unavailable SMT capture");
      terms[arg] = std::string(found->second);
      if (stateTables.contains(found->second))
        stateTables[terms[arg]] = stateTables[found->second];
    }
    for (Operation &step : bodyBlock.without_terminator()) {
      if (isa<gf::ReadOp, gf::WriteOp>(step)) {
        auto access = plan.stateAccesses.find(&step);
        if (access == plan.stateAccesses.end())
          return step.emitOpError("expected local SMT state");
        unsigned slotIdx = access->second;
        auto &slot = candidate[slotIdx];
        if (auto write = dyn_cast<gf::WriteOp>(step)) {
          if (plan.writePaths.contains(&step))
            return step.emitOpError("SMT field-path writes are unsupported");
          auto found = terms.find(write.getValue());
          if (found == terms.end())
            return step.emitOpError("unavailable SMT write value");
          if (Value idxVal = write.getIndex()) {
            if (!stateIsTable[slotIdx])
              return step.emitOpError(
                  "indexed SMT write requires a Table state variable");
            auto idxFound = terms.find(idxVal);
            auto idxW =
                hardware.getPackedWidth(idxVal.getType(), {}, &step);
            if (idxFound == terms.end() || failed(idxW))
              return step.emitOpError("unavailable SMT Table write index");
            const TableMeta meta = stateTables[committed[slotIdx]];
            unsigned cmpW = std::max<unsigned>(*idxW, meta.indexWidth + 1);
            std::string bound = bvFromU64(meta.size, cmpW);
            std::string storeTerm = "v" + std::to_string(serial++);
            if (!fourState) {
              std::string normIdx =
                  resizeIndexExpr(idxFound->second, *idxW, meta.indexWidth);
              std::string cmpIdx =
                  resizeIndexExpr(idxFound->second, *idxW, cmpW);
              body << "(define-fun " << storeTerm << " () (Array (_ BitVec "
                   << meta.indexWidth << ") (_ BitVec " << meta.elementWidth
                   << ")) (ite (bvult " << cmpIdx << " " << bound << ") (store "
                   << slot << " " << normIdx << " " << found->second << ") "
                   << slot << "))\n";
            } else {
              std::string normIdx = resizeIndexExpr(idxFound->second + "_v",
                                                    *idxW, meta.indexWidth);
              std::string cmpIdx =
                  resizeIndexExpr(idxFound->second + "_v", *idxW, cmpW);
              std::string idxKnown =
                  "(= " + idxFound->second + "_k " + bvOnes(*idxW) + ")";
              std::string inB = "(bvult " + cmpIdx + " " + bound + ")";
              std::string arrSort = "(Array (_ BitVec " +
                                    std::to_string(meta.indexWidth) +
                                    ") (_ BitVec " +
                                    std::to_string(meta.elementWidth) + "))";
              std::string zeroArr =
                  "((as const " + arrSort + ") " + bvZeros(meta.elementWidth) +
                  ")";
              body << "(define-fun " << storeTerm << "_v () " << arrSort
                   << " (ite " << idxKnown << " (ite " << inB << " (store "
                   << slot << "_v " << normIdx << " " << found->second << "_v) "
                   << slot << "_v) " << zeroArr << "))\n";
              body << "(define-fun " << storeTerm << "_k () " << arrSort
                   << " (ite " << idxKnown << " (ite " << inB << " (store "
                   << slot << "_k " << normIdx << " " << found->second << "_k) "
                   << slot << "_k) " << zeroArr << "))\n";
              body << "(define-fun " << storeTerm << "_z () " << arrSort
                   << " (ite " << idxKnown << " (ite " << inB << " (store "
                   << slot << "_z " << normIdx << " (bvand " << found->second
                   << "_z (bvnot " << found->second << "_k))) " << slot
                   << "_z) " << zeroArr << "))\n";
            }
            interpretedTerms.insert(idxFound->second);
            crossBitTerms.insert(idxFound->second);
            selectEdges.push_back({storeTerm, found->second, slot});
            bitwiseEdges.push_back({storeTerm, {found->second, slot}});
            recordOpDigest(storeTerm, "table_store", meta.elementWidth,
                           {slot, idxFound->second, found->second},
                           std::to_string(meta.size));
            stateTables[storeTerm] = meta;
            if (graph) {
              json::Object attrs;
              attrs["table"] = meta.name;
              attrs["size"] = meta.size;
              graph->node(storeTerm, "table_store", meta.elementWidth,
                          {slot, idxFound->second, found->second},
                          std::move(attrs));
              graph->order.emplace_back(storeTerm);
            }
            slot = storeTerm;
          } else {
            if (stateIsTable[slotIdx])
              stateTables[found->second] = stateTables[committed[slotIdx]];
            slot = found->second;
          }
        } else {
          terms[step.getResult(0)] = slot;
          if (stateIsTable[slotIdx])
            stateTables[slot] = stateTables[committed[slotIdx]];
        }
        if (graph)
          graph->accesses.emplace_back(
              json::Object{{"op", isa<gf::WriteOp>(step) ? "write" : "read"},
                           {"name", stateNames[slotIdx]},
                           {"term", slot}});
      } else if (failed(compute(step))) {
        return failure();
      }
    }
    auto values = cast<gf::YieldOp>(bodyBlock.getTerminator()).getValues();
    for (auto use : rule.resultUses) {
      auto found = terms.find(values[use.getOrdinal()]);
      if (found == terms.end())
        return use.emitOpError("missing SMT result");
      terms[use.getValue()] = std::string(found->second);
    }
    return success();
  }

public:
  StepEmitter(ModuleOp package, llvm::raw_ostream &out, StepGraph *graph,
              bool fourState, bool modular, bool verifyTwoState = false)
      : hardware(package), out(out), graph(graph),
        fourState(fourState || verifyTwoState),
        modular(modular || verifyTwoState), verifyTwoState(verifyTwoState),
        body(bodyText) {
    if (graph) {
      graph->fourState = fourState;
      graph->modular = modular;
    }
  }

  LogicalResult emit(const gf::StructuredProgram &program) {
    const auto &d = program.definitions[program.rootIndex];
    auto module = d.module;
    auto root = program.root;
    if (root.getKind() != "module" || program.definitions.size() != 1 ||
        d.explicitDomains || !d.clocked || d.clocked->rules.size() != 1 ||
        d.hasChecks() || !d.clockedCalls.empty() ||
        !d.inputAvailability.empty() || !d.outputAvailability.empty())
      return module.emitOpError(
          "SMT requires one flat, implicitly clocked Rule without availability");
    const auto &plan = *d.clocked;
    if (!plan.methods.empty() || !plan.memories.empty() ||
        plan.rules.front().sampled || (!modular && !plan.fifos.empty()))
      return module.emitOpError(
          "SMT does not handle resources, Methods or sampling");

    for (auto [fifoIdx, fifo] : llvm::enumerate(plan.fifos)) {
      gf::InstanceOp fifoInst = fifo.instance;
      if (!simple(fifoInst.getSymName()) ||
          !isa<ac::BitsType>(fifo.element))
        return fifoInst.emitOpError(
            "modular SMT FIFO requires simple name and scalar Bits payload");
      auto elemW = hardware.getPackedWidth(fifo.element, {}, fifoInst);
      if (failed(elemW))
        return failure();
      if (graph) {
        graph->fifos.emplace_back(json::Object{
            {"index", fifoIdx},
            {"name", fifoInst.getSymName().str()},
            {"depth", fifo.depth},
            {"latency", fifo.latency},
            {"element_width", *elemW},
            {"downstream_pop", fifo.downstreamPop},
        });
      }
    }

    for (auto [index, input] :
         llvm::enumerate(module.getBody().front().getArguments())) {
      StringRef name =
          cast<StringAttr>(module.getInputNames()[index]).getValue();
      if (!simple(name) || !isa<ac::BitsType>(input.getType()))
        return module.emitOpError(
            "SMT requires simple names and scalar Bits inputs");
      auto width = hardware.getPackedWidth(input.getType(), {}, module);
      if (failed(width))
        return failure();
      inputNames.push_back(name.str());
      terms[input] = "i_" + name.str();
      termWidths[input] = *width;
      declareScalar(terms[input], *width, /*constrainFourState=*/true);
      if (!fourState)
        staticallyKnownTerms.insert(terms[input]);
      recordLeafDigest(terms[input], "input", *width);
      if (graph)
        graph->node(terms[input], "input", *width);
    }

    auto extractPattern4 =
        [&](Value val, Operation *site) -> std::optional<std::string> {
      if (auto c4 = val.getDefiningOp<ac::BitsConstant4Op>())
        return c4.getPattern().str();
      if (auto c2 = val.getDefiningOp<ac::BitsConstantOp>()) {
        auto w = hardware.getPackedWidth(val.getType(), {}, site);
        auto num = ac::directBitsConstantInteger(c2.getValue());
        if (failed(w) || !num || *w == 0)
          return std::nullopt;
        llvm::APSInt bits(num.getCanonicalValue());
        if (bits.isNegative())
          return std::nullopt;
        llvm::APInt ext = bits.zextOrTrunc(*w);
        llvm::SmallString<64> raw;
        ext.toStringUnsigned(raw, /*Radix=*/2);
        std::string padded(*w > raw.size() ? *w - raw.size() : 0, '0');
        padded += raw.str();
        return padded;
      }
      return std::nullopt;
    };

    for (auto var : plan.variables) {
      if (!simple(var.getSymName()) || var.getResetValue() ||
          var->hasAttr("ac.payload_constraint"))
        return var.emitOpError(
            "SMT requires a simple state variable without custom reset");
      std::string name = var.getSymName().str();
      if (auto tableType =
              dyn_cast<ac::TableType>(var.getInitial().getType())) {
        if (tableType.getShape().size() != 1 ||
            !isa<ac::BitsType>(tableType.getElementType()))
          return var.emitOpError(
              "SMT Table requires rank-1 scalar Bits elements");
        auto splat = var.getInitial().getDefiningOp<ac::TableSplatOp>();
        auto patternOpt =
            splat ? extractPattern4(splat.getInput(), var) : std::nullopt;
        if (!patternOpt ||
            (!fourState &&
             StringRef(*patternOpt).find_first_not_of("01") != StringRef::npos))
          return var.emitOpError(
              "SMT Table requires a constant table.splat initializer");
        StringRef pattern(*patternOpt);
        auto tableSize = hardware.getTableSize(tableType, {}, var);
        auto elemW =
            hardware.getPackedWidth(tableType.getElementType(), {}, var);
        if (failed(tableSize) || failed(elemW) || *tableSize == 0)
          return failure();
        hasTables = true;
        unsigned idxW =
            std::max<unsigned>(1, llvm::Log2_64_Ceil(*tableSize));
        TableMeta meta{name, *tableSize, idxW, *elemW};
        stateNames.push_back(name);
        stateIsTable.push_back(true);
        stateWidths.push_back(*elemW);
        committed.push_back("q_" + name);
        stateTables[committed.back()] = meta;
        for (StringRef prefix : {"q_", "n_", "init_"})
          declareTable(prefix.str() + name, meta);
        if (!fourState) {
          body << "(assert (= init_" << name << " ((as const (Array (_ BitVec "
               << idxW << ") (_ BitVec " << *elemW << "))) #b" << pattern
               << ")))\n";
        } else {
          auto planes = decodePattern4(pattern);
          std::string arrSort = "(Array (_ BitVec " + std::to_string(idxW) +
                                ") (_ BitVec " + std::to_string(*elemW) + "))";
          body << "(assert (= init_" << name << "_v ((as const " << arrSort
               << ") #b" << planes.v << ")))\n";
          body << "(assert (= init_" << name << "_k ((as const " << arrSort
               << ") #b" << planes.k << ")))\n";
          body << "(assert (= init_" << name << "_z ((as const " << arrSort
               << ") #b" << planes.z << ")))\n";
        }
        recordLeafDigest(committed.back(), "table_state", *elemW,
                         std::to_string(*tableSize) + ":" + pattern.str());
        if (graph) {
          auto rk = var->getAttrOfType<StringAttr>("reset_kind");
          graph->tables[name] = json::Object{
              {"size", *tableSize},
              {"index_width", idxW},
              {"element_width", *elemW},
              {"init_bits", pattern.str()},
              {"reset_kind", rk ? rk.getValue().str() : std::string("sync")},
          };
          json::Object attrs;
          attrs["size"] = *tableSize;
          attrs["index_width"] = idxW;
          graph->node(committed.back(), "table_state", *elemW, {},
                      std::move(attrs));
        }
        continue;
      }

      auto patternOpt = extractPattern4(var.getInitial(), var);
      if (!patternOpt ||
          (!fourState &&
           StringRef(*patternOpt).find_first_not_of("01") != StringRef::npos))
        return var.emitOpError(
            "SMT requires a simple scalar variable with a constant initializer");
      StringRef pattern(*patternOpt);
      uint64_t width = pattern.size();
      stateNames.push_back(name);
      stateIsTable.push_back(false);
      stateWidths.push_back(width);
      committed.push_back("q_" + name);
      declareScalar("q_" + name, width, /*constrainFourState=*/true);
      declareScalar("n_" + name, width, /*constrainFourState=*/false);
      declareScalar("init_" + name, width, /*constrainFourState=*/false);
      if (!fourState) {
        body << "(assert (= init_" << name << " #b" << pattern << "))\n";
        staticallyKnownTerms.insert("q_" + name);
      } else {
        auto planes = decodePattern4(pattern);
        body << "(assert (= init_" << name << "_v #b" << planes.v << "))\n";
        body << "(assert (= init_" << name << "_k #b" << planes.k << "))\n";
        body << "(assert (= init_" << name << "_z #b" << planes.z << "))\n";
      }
      recordLeafDigest(committed.back(), "state", width, pattern.str());
      if (graph) {
        graph->node(committed.back(), "state", width);
        graph->init[name] = pattern.str();
      }
    }

    candidate = committed;
    for (unsigned node : d.order) {
      if (node == d.wires.size()) {
        if (failed(transaction(plan)))
          return failure();
        continue;
      }
      const auto &wire = d.wires[node];
      Value v = wire.endpoint.value;
      if (!wire.endpoint.path.empty())
        return module.emitOpError("SMT requires scalar or rank-1 Table wires");
      if (wire.state) {
        if (!isa<ac::BitsType, ac::TableType>(v.getType()))
          return module.emitOpError("unsupported SMT state wire type");
        terms[v] = committed[*wire.state];
        continue;
      }
      if (modular && wire.fifoQuery) {
        const auto &fifo = plan.fifos[wire.fifoQuery->first];
        gf::InstanceOp fifoInst = fifo.instance;
        StringRef qKind =
            wire.fifoQuery->second == gf::StructuredFifoQuery::Ready
                ? "ready"
                : (wire.fifoQuery->second == gf::StructuredFifoQuery::Valid
                       ? "valid"
                       : "data");
        std::string cutTerm =
            ("i_fifo_" + fifoInst.getSymName() + "_" + qKind).str();
        if (!termDigests.contains(cutTerm)) {
          declareScalar(cutTerm, wire.width, /*constrainFourState=*/true);
          fifoCutWidths.emplace_back(cutTerm, wire.width);
          recordLeafDigest(cutTerm, "fifo_cut", wire.width);
          if (graph)
            graph->node(cutTerm, "fifo_cut", wire.width);
        }
        terms[v] = cutTerm;
        continue;
      }
      if (!isa<ac::BitsType>(v.getType()))
        return module.emitOpError("SMT requires scalar Bits wires");
      if (isa<BlockArgument>(v) || wire.ruleResult)
        continue;
      if (failed(compute(*v.getDefiningOp())))
        return failure();
    }

    for (auto [index, value] : llvm::enumerate(candidate)) {
      if (stateIsTable[index]) {
        if (!fourState) {
          body << "(assert (= n_" << stateNames[index] << " " << value << "))\n";
        } else {
          for (StringRef plane : {"_v", "_k", "_z"})
            body << "(assert (= n_" << stateNames[index] << plane << " "
                 << value << plane << "))\n";
        }
      } else {
        equationScalar("n_" + stateNames[index], value);
      }
      if (graph)
        graph->next[stateNames[index]] = value;
    }

    llvm::StringMap<std::string> outputMap;
    for (const auto &result : d.outputs) {
      StringRef name =
          cast<StringAttr>(module.getOutputNames()[result.port.port]).getValue();
      const auto &wire = d.wires[result.wire];
      auto found = terms.find(wire.endpoint.value);
      if (found == terms.end() || !simple(name))
        return module.emitOpError("unsupported SMT output");
      declareScalar("o_" + name.str(), wire.width,
                    /*constrainFourState=*/false);
      equationScalar("o_" + name.str(), found->second);
      outputMap[name] = found->second;
      if (graph)
        graph->outputs[name.str()] = found->second;
    }

    if (verifyTwoState) {
      // Inductive 4-state X/Z-freedom hypothesis: inputs, committed states,
      // and modular FIFO cut-points carry fully known 2-state values.
      for (auto [index, input] :
           llvm::enumerate(module.getBody().front().getArguments())) {
        uint64_t w = termWidths.lookup(input);
        std::string sym = "i_" + inputNames[index];
        body << "(assert (= " << sym << "_k " << bvOnes(w) << "))\n"
             << "(assert (= " << sym << "_z " << bvZeros(w) << "))\n";
      }
      for (const auto &[cutSym, w] : fifoCutWidths) {
        body << "(assert (= " << cutSym << "_k " << bvOnes(w) << "))\n"
             << "(assert (= " << cutSym << "_z " << bvZeros(w) << "))\n";
      }
      SmallVector<std::string> leakDisjuncts;
      for (auto [idx, sName] : llvm::enumerate(stateNames)) {
        if (stateIsTable[idx]) {
          const auto &meta = stateTables.lookup("q_" + sName);
          std::string arrSort =
              "(Array (_ BitVec " + std::to_string(meta.indexWidth) +
              ") (_ BitVec " + std::to_string(meta.elementWidth) + "))";
          std::string allKnown =
              "((as const " + arrSort + ") " + bvOnes(meta.elementWidth) + ")";
          std::string allNoZ =
              "((as const " + arrSort + ") " + bvZeros(meta.elementWidth) + ")";
          body << "(assert (= q_" << sName << "_k " << allKnown << "))\n"
               << "(assert (= q_" << sName << "_z " << allNoZ << "))\n";
          std::string witness = "witness_idx_" + std::to_string(idx);
          body << "(declare-fun " << witness << " () (_ BitVec "
               << meta.indexWidth << "))\n";
          leakDisjuncts.push_back("(distinct (select init_" + sName + "_k " +
                                  witness + ") " + bvOnes(meta.elementWidth) +
                                  ")");
          leakDisjuncts.push_back("(distinct (select n_" + sName + "_k " +
                                  witness + ") " + bvOnes(meta.elementWidth) +
                                  ")");
        } else {
          uint64_t w = stateWidths[idx];
          body << "(assert (= q_" << sName << "_k " << bvOnes(w) << "))\n"
               << "(assert (= q_" << sName << "_z " << bvZeros(w) << "))\n";
          leakDisjuncts.push_back("(distinct init_" + sName + "_k " +
                                  bvOnes(w) + ")");
          leakDisjuncts.push_back("(distinct init_" + sName + "_z " +
                                  bvZeros(w) + ")");
          leakDisjuncts.push_back("(distinct n_" + sName + "_k " + bvOnes(w) +
                                  ")");
          leakDisjuncts.push_back("(distinct n_" + sName + "_z " + bvZeros(w) +
                                  ")");
        }
      }
      for (const auto &result : d.outputs) {
        StringRef name =
            cast<StringAttr>(module.getOutputNames()[result.port.port])
                .getValue();
        uint64_t w = d.wires[result.wire].width;
        leakDisjuncts.push_back("(distinct o_" + name.str() + "_k " +
                                bvOnes(w) + ")");
        leakDisjuncts.push_back("(distinct o_" + name.str() + "_z " +
                                bvZeros(w) + ")");
      }
      if (leakDisjuncts.empty()) {
        body << "(assert false)\n";
      } else {
        body << "(assert (or";
        for (const auto &term : leakDisjuncts)
          body << " " << term;
        body << "))\n";
      }
      body << "(check-sat)\n";
    }

    populateMetadata(outputMap);
    out << "; Structured GFIR (" << (fourState ? "four-state" : "two-state")
        << "): one successful step, no reset or discard\n"
        << "(set-logic " << (hasTables ? "QF_ABV" : "QF_BV") << ")\n"
        << body.str();
    return success();
  }
};

// Compositional modular 2-state X/Z-freedom SMT generator for hierarchical,
// multi-rule, and struct-typed GFIR packages (`--verify-two-state`).
// Under the inductive 2-state hypothesis (inputs, initialized states, and
// already-verified child module/FIFO outputs carry fully known 2-state values),
// checks whether any reachable module in the package can synthesize or leak an
// unknown (X) or high-impedance (Z) value via 4-state constants, case_eq,
// uninitialized memory reads, division/modulo by zero, or out-of-bounds table
// lookups (`QF_BV`).
LogicalResult emitCompositionalTwoStateSmt(ModuleOp package,
                                           const gf::StructuredProgram &program,
                                           llvm::raw_ostream &out) {
  ac::HardwareAnalysis analysis(package);
  llvm::StringMap<const gf::StructuredDefinition *> defs;
  for (const auto &d : program.definitions) {
    auto m = d.module;
    defs.try_emplace(m.getSymName(), &d);
  }

  out << "; Compositional modular Structured GFIR 2-state X/Z-freedom proof\n"
      << "(set-logic QF_BV)\n";

  SmallVector<std::string> leakDisjuncts;
  unsigned symId = 0;

  llvm::DenseSet<Operation *> visited;
  SmallVector<const gf::StructuredDefinition *> worklist{
      &program.definitions[program.rootIndex]};
  while (!worklist.empty()) {
    const auto &def = *worklist.pop_back_val();
    auto mod = def.module;
    if (!visited.insert(mod).second)
      continue;
    if (def.hasChecks() || (def.clocked && !def.clocked->memories.empty())) {
      leakDisjuncts.push_back("true");
      continue;
    }

    // Check initial values of all state variables for 4-state X/Z patterns.
    if (def.clocked) {
      for (auto varOp : def.clocked->variables) {
        varOp.getInitial().getDefiningOp()->walk([&](Operation *op) {
          if (auto c4 = dyn_cast<ac::BitsConstant4Op>(op))
            if (c4.getPattern().contains('x') || c4.getPattern().contains('z'))
              leakDisjuncts.push_back("true");
        });
      }
    }

    // Walk all operations in module & rules, generating QF_BV hazard disjuncts
    // for potential X-producing operations (TableGetOp out-of-range index,
    // udiv/urem zero divisor, BitsConstant4Op X/Z literals, case_eq).
    mod.walk([&](Operation *op) {
      if (auto inst = dyn_cast<gf::InstanceOp>(op)) {
        if (auto *child = defs.lookup(inst.getCalleeAttr().getValue()))
          worklist.push_back(child);
        return;
      }
      if (op->hasAttr("ac.verification_observer")) {
        leakDisjuncts.push_back("true");
        return;
      }
      if (auto c4 = dyn_cast<ac::BitsConstant4Op>(op)) {
        if (c4.getPattern().contains('x') || c4.getPattern().contains('z'))
          leakDisjuncts.push_back("true");
        return;
      }
      if (auto cmp = dyn_cast<ac::BitsCompareOp>(op)) {
        if (cmp.getPredicate() == "case_eq")
          leakDisjuncts.push_back("true");
        return;
      }
      if (auto bin = dyn_cast<ac::BitsBinaryOp>(op)) {
        if (bin.getOpcode() == "udiv" || bin.getOpcode() == "urem") {
          auto wOr = analysis.getPackedWidth(bin.getRhs().getType(), {}, bin);
          if (failed(wOr) || *wOr == 0) {
            leakDisjuncts.push_back("true");
            return;
          }
          if (auto c = bin.getRhs().getDefiningOp<ac::BitsConstantOp>()) {
            auto n = ac::directBitsConstantInteger(c.getValue());
            if (n && n.getCanonicalValue() != "0") {
              std::string s = "div_rhs_" + std::to_string(symId++);
              llvm::APSInt val(n.getCanonicalValue());
              llvm::APInt trunc = val.zextOrTrunc(*wOr);
              llvm::SmallString<64> bits;
              trunc.toStringUnsigned(bits, 2);
              std::string pad(*wOr > bits.size() ? *wOr - bits.size() : 0, '0');
              out << "(define-fun " << s << " () (_ BitVec " << *wOr << ") #b"
                  << pad << bits << ")\n";
              leakDisjuncts.push_back("(= " + s + " (_ bv0 " +
                                      std::to_string(*wOr) + "))");
              return;
            }
          }
          std::string s = "div_rhs_" + std::to_string(symId++);
          out << "(declare-const " << s << " (_ BitVec " << *wOr << "))\n";
          leakDisjuncts.push_back("(= " + s + " (_ bv0 " +
                                  std::to_string(*wOr) + "))");
        }
        return;
      }
      if (auto get = dyn_cast<ac::TableGetOp>(op)) {
        auto tblTy = dyn_cast<ac::TableType>(get.getInput().getType());
        if (!tblTy) {
          leakDisjuncts.push_back("true");
          return;
        }
        auto tSz = analysis.getTableSize(tblTy, {}, get);
        auto idxW = analysis.getPackedWidth(get.getIndex().getType(), {}, get);
        if (failed(tSz) || failed(idxW) || *tSz == 0) {
          leakDisjuncts.push_back("true");
          return;
        }
        unsigned cmpW = std::max<unsigned>(
            static_cast<unsigned>(*idxW),
            std::max<unsigned>(1u, llvm::bit_width(*tSz)));
        std::string idxSym = "tbl_idx_" + std::to_string(symId++);
        if (auto c = get.getIndex().getDefiningOp<ac::BitsConstantOp>()) {
          auto n = ac::directBitsConstantInteger(c.getValue());
          if (n) {
            llvm::APSInt val(n.getCanonicalValue());
            llvm::APInt trunc = val.zextOrTrunc(*idxW);
            llvm::SmallString<64> bits;
            trunc.toStringUnsigned(bits, 2);
            std::string pad(*idxW > bits.size() ? *idxW - bits.size() : 0, '0');
            out << "(define-fun " << idxSym << " () (_ BitVec " << *idxW
                << ") #b" << pad << bits << ")\n";
          } else {
            out << "(declare-const " << idxSym << " (_ BitVec " << *idxW
                << "))\n";
          }
        } else {
          out << "(declare-const " << idxSym << " (_ BitVec " << *idxW
              << "))\n";
        }
        std::string extIdx =
            cmpW > *idxW
                ? "((_ zero_extend " + std::to_string(cmpW - *idxW) + ") " +
                      idxSym + ")"
                : idxSym;
        leakDisjuncts.push_back("(bvuge " + extIdx + " (_ bv" +
                                std::to_string(*tSz) + " " +
                                std::to_string(cmpW) + "))");
      }
    });
  }

  if (leakDisjuncts.empty()) {
    out << "(assert false)\n";
  } else {
    out << "(assert (or";
    for (const auto &d : leakDisjuncts)
      out << " " << d;
    out << "))\n";
  }
  out << "(check-sat)\n";
  return success();
}

} // namespace

int main(int argc, char **argv) {
  auto usage = []() {
    llvm::errs() << "usage: pycircuit-gfir-smt GFIR.mlir [--graph graph.json] "
                    "[--four-state] [--modular] [--verify-two-state]\n";
    return 2;
  };
  if (argc < 2)
    return usage();
  StringRef inputPath = argv[1];
  std::optional<StringRef> graphPath;
  bool fourState = false;
  bool modular = false;
  bool verifyTwoState = false;
  for (int i = 2; i < argc; ++i) {
    StringRef arg = argv[i];
    if (arg == "--graph") {
      if (i + 1 >= argc || graphPath.has_value())
        return usage();
      graphPath = argv[++i];
    } else if (arg == "--four-state") {
      fourState = true;
    } else if (arg == "--modular") {
      modular = true;
    } else if (arg == "--verify-two-state") {
      verifyTwoState = true;
    } else {
      return usage();
    }
  }
  if (graphPath &&
      (*graphPath == "-" || llvm::sys::fs::equivalent(inputPath, *graphPath))) {
    llvm::errs() << "graph must go to a separate file\n";
    return 2;
  }

  DialectRegistry dialects;
  dialects.insert<ac::ACIRDialect, gf::GFIRDialect>();
  MLIRContext context(dialects);
  context.loadAllAvailableDialects();
  auto package = parseSourceFile<ModuleOp>(inputPath, &context);
  if (!package || failed(mlir::verify(*package)))
    return 1;
  auto program = gf::analyzeStructured(*package);
  if (failed(program))
    return 1;
  std::string text;
  llvm::raw_string_ostream out(text);
  StepGraph graph;
  if (verifyTwoState && !graphPath) {
    bool flatOk = false;
    {
      ScopedDiagnosticHandler quiet(&context,
                                    [](Diagnostic &) { return success(); });
      flatOk = succeeded(StepEmitter(*package, out, nullptr, fourState, modular,
                                     /*verifyTwoState=*/true)
                             .emit(*program));
    }
    if (!flatOk) {
      text.clear();
      if (failed(emitCompositionalTwoStateSmt(*package, *program, out)))
        return 1;
    }
  } else if (failed(StepEmitter(*package, out, graphPath ? &graph : nullptr,
                                fourState, modular, verifyTwoState)
                        .emit(*program))) {
    return 1;
  }
  if (graphPath) {
    if (auto err = graph.write(*graphPath)) {
      llvm::logAllUnhandledErrors(std::move(err), llvm::errs(), "graph: ");
      return 1;
    }
  }
  llvm::outs() << text;
  return 0;
}
