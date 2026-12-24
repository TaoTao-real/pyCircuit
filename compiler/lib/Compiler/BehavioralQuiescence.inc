// SPDX-License-Identifier: BSD-3-Clause
// Included by BehavioralEmitCpp.cpp.
// Proof-gated non-rising half-cycle elision and per-instance synchronous
// fixed-point / Z3-certified combinational don't-care quiescence gating.

namespace {

std::string findZ3Executable() {
  if (const char *overridePath = std::getenv("PYCIRCUIT_Z3")) {
    if (overridePath[0] != '\0' && llvm::sys::fs::can_execute(overridePath))
      return std::string(overridePath);
  }
  if (auto found = llvm::sys::findProgramByName("z3"))
    return *found;
  if (const char *py = std::getenv("PYC_LOCAL_PYTHON")) {
    if (py[0] != '\0') {
      llvm::SmallString<256> sibling(llvm::sys::path::parent_path(py));
      llvm::sys::path::append(sibling, "z3");
      if (llvm::sys::fs::can_execute(sibling))
        return std::string(sibling.str());
    }
  }
  return {};
}

struct Z3QueryStats {
  uint64_t totalQueries = 0;
  uint64_t memoryCacheHits = 0;
  uint64_t diskCacheHits = 0;
  uint64_t processInvocations = 0;
  uint64_t totalSolverMicroseconds = 0;
};

Z3QueryStats &activeZ3QueryStats() {
  static Z3QueryStats stats;
  return stats;
}

void resetZ3QueryStats() { activeZ3QueryStats() = Z3QueryStats{}; }

void dumpZ3QueryStatsIfRequested(StringRef rootModule) {
  const char *statsPath = std::getenv("PYCIRCUIT_Z3_STATS_OUT");
  if (!statsPath || statsPath[0] == '\0')
    return;
  const auto &st = activeZ3QueryStats();
  std::error_code ec;
  llvm::raw_fd_ostream out(statsPath, ec, llvm::sys::fs::OF_Text);
  if (ec)
    return;
  llvm::json::Object obj{
      {"root_module", rootModule.str()},
      {"total_queries", static_cast<int64_t>(st.totalQueries)},
      {"memory_cache_hits", static_cast<int64_t>(st.memoryCacheHits)},
      {"disk_cache_hits", static_cast<int64_t>(st.diskCacheHits)},
      {"process_invocations", static_cast<int64_t>(st.processInvocations)},
      {"solver_microseconds", static_cast<int64_t>(st.totalSolverMicroseconds)},
      {"solver_milliseconds",
       static_cast<double>(st.totalSolverMicroseconds) / 1000.0},
  };
  out << llvm::json::Value(std::move(obj)) << "\n";
}

bool parseZ3AnswerLines(StringRef buffer,
                        SmallVectorImpl<std::string> &answers) {
  answers.clear();
  SmallVector<StringRef, 16> lines;
  buffer.split(lines, '\n', -1, /*KeepEmpty=*/false);
  for (StringRef raw : lines) {
    StringRef trimmed = raw.trim();
    if (trimmed.empty())
      continue;
    if (trimmed == "unsat" || trimmed == "sat" || trimmed == "unknown" ||
        trimmed == "timeout") {
      answers.push_back(trimmed.str());
    } else {
      answers.clear();
      return false;
    }
  }
  return !answers.empty();
}

bool isCacheableZ3AnswerVector(ArrayRef<std::string> answers) {
  return !answers.empty() && llvm::all_of(answers, [](const std::string &a) {
           return a == "sat" || a == "unsat";
         });
}

bool runZ3Script(StringRef smtScript, SmallVectorImpl<std::string> &answers,
                 unsigned timeoutSeconds = 5) {
  auto &stats = activeZ3QueryStats();
  ++stats.totalQueries;

  const std::string z3Bin = findZ3Executable();
  if (z3Bin.empty())
    return false;
  const char *customZ3 = std::getenv("PYCIRCUIT_Z3");
  const bool customSolverOverride = customZ3 && customZ3[0] != '\0';

  llvm::SHA256 hasher;
  hasher.update("pyc-z3-v2:" + std::to_string(timeoutSeconds) + "\n");
  if (customSolverOverride)
    hasher.update("z3bin:" + z3Bin + "\n");
  hasher.update(smtScript);
  const std::string digestHex = llvm::toHex(hasher.final(), /*LowerCase=*/true);

  static std::unordered_map<std::string, SmallVector<std::string, 4>> memCache;
  if (auto it = memCache.find(digestHex); it != memCache.end()) {
    ++stats.memoryCacheHits;
    answers.assign(it->second.begin(), it->second.end());
    return true;
  }

  llvm::SmallString<256> diskCacheFile;
  if (const char *cacheDir = std::getenv("PYCIRCUIT_Z3_CACHE_DIR")) {
    if (cacheDir[0] != '\0' &&
        !llvm::sys::fs::create_directories(cacheDir, /*IgnoreExisting=*/true)) {
      diskCacheFile = cacheDir;
      llvm::sys::path::append(diskCacheFile, digestHex + ".z3ans");
      if (auto cachedBuf = llvm::MemoryBuffer::getFile(diskCacheFile)) {
        SmallVector<std::string, 4> diskAns;
        if (parseZ3AnswerLines((*cachedBuf)->getBuffer(), diskAns) &&
            isCacheableZ3AnswerVector(diskAns)) {
          ++stats.diskCacheHits;
          memCache.emplace(digestHex, diskAns);
          answers.assign(diskAns.begin(), diskAns.end());
          return true;
        }
      }
    }
  }

  llvm::SmallString<128> inPath, outPath, errPath;
  int inFd = -1, outFd = -1, errFd = -1;
  if (llvm::sys::fs::createTemporaryFile("pyc-formal-in", "smt2", inFd,
                                         inPath) ||
      llvm::sys::fs::createTemporaryFile("pyc-formal-out", "txt", outFd,
                                         outPath) ||
      llvm::sys::fs::createTemporaryFile("pyc-formal-err", "txt", errFd,
                                         errPath)) {
    if (inFd != -1) {
      llvm::sys::fs::closeFile(inFd);
      llvm::sys::fs::remove(inPath);
    }
    if (outFd != -1) {
      llvm::sys::fs::closeFile(outFd);
      llvm::sys::fs::remove(outPath);
    }
    return false;
  }
  {
    llvm::raw_fd_ostream out(inFd, /*shouldClose=*/true);
    out << smtScript;
  }
  llvm::sys::fs::closeFile(outFd);
  llvm::sys::fs::closeFile(errFd);

  std::string timeoutArg = "-T:" + std::to_string(timeoutSeconds);
  SmallVector<StringRef, 4> args{z3Bin, "-smt2", timeoutArg, inPath.str()};
  std::optional<StringRef> redirects[] = {std::nullopt, StringRef(outPath),
                                          StringRef(errPath)};
  ++stats.processInvocations;
  const auto t0 = std::chrono::steady_clock::now();
  int rc = llvm::sys::ExecuteAndWait(z3Bin, args, std::nullopt, redirects,
                                     timeoutSeconds + 2);
  const auto t1 = std::chrono::steady_clock::now();
  stats.totalSolverMicroseconds += static_cast<uint64_t>(
      std::chrono::duration_cast<std::chrono::microseconds>(t1 - t0).count());

  auto bufOrErr = llvm::MemoryBuffer::getFile(outPath);
  auto errBufOrErr = llvm::MemoryBuffer::getFile(errPath);
  llvm::sys::fs::remove(inPath);
  llvm::sys::fs::remove(outPath);
  llvm::sys::fs::remove(errPath);
  if (rc != 0 || !bufOrErr || !errBufOrErr ||
      !(*errBufOrErr)->getBuffer().trim().empty())
    return false;

  if (!parseZ3AnswerLines((*bufOrErr)->getBuffer(), answers))
    return false;

  if (isCacheableZ3AnswerVector(answers)) {
    SmallVector<std::string, 4> saved(answers.begin(), answers.end());
    memCache.emplace(digestHex, saved);
    if (!diskCacheFile.empty()) {
      llvm::SmallString<256> tmpDiskFile;
      int tmpFd = -1;
      if (!llvm::sys::fs::createUniqueFile(diskCacheFile + ".tmp-%%%%%%", tmpFd,
                                           tmpDiskFile)) {
        {
          llvm::raw_fd_ostream dOut(tmpFd, /*shouldClose=*/true);
          for (const auto &line : answers)
            dOut << line << "\n";
        }
        if (llvm::sys::fs::rename(tmpDiskFile, diskCacheFile))
          llvm::sys::fs::remove(tmpDiskFile);
      }
    }
  }
  return true;
}

std::string smtBvConst(const llvm::APInt &val) {
  unsigned width = val.getBitWidth();
  llvm::SmallString<64> bin;
  val.toStringUnsigned(bin, /*Radix=*/2);
  std::string padded(width > bin.size() ? width - bin.size() : 0, '0');
  padded += bin.str();
  return "#b" + padded;
}

std::string smtNormalizeShift(StringRef amtTerm, unsigned amtWidth,
                              unsigned targetWidth) {
  if (amtWidth == targetWidth)
    return amtTerm.str();
  if (amtWidth < targetWidth)
    return "((_ zero_extend " + std::to_string(targetWidth - amtWidth) + ") " +
           amtTerm.str() + ")";
  std::string hi = "((_ extract " + std::to_string(amtWidth - 1) + " " +
                   std::to_string(targetWidth) + ") " + amtTerm.str() + ")";
  std::string lo = "((_ extract " + std::to_string(targetWidth - 1) + " 0) " +
                   amtTerm.str() + ")";
  std::string zeros = "#b" + std::string(amtWidth - targetWidth, '0');
  std::string ones = "#b" + std::string(targetWidth, '1');
  return "(ite (distinct " + hi + " " + zeros + ") " + ones + " " + lo + ")";
}

} // namespace

bool BehavioralEmitter::isTwoStateQfBvBitOp(Operation *op) const {
  if (!isTotalBitOperation(op))
    return false;
  if (auto c4 = dyn_cast<ac::BitsConstant4Op>(op))
    if (c4.getPattern().contains('x') || c4.getPattern().contains('z'))
      return false;
  if (auto bin = dyn_cast<ac::BitsBinaryOp>(op)) {
    StringRef code = bin.getOpcode();
    if (code == "udiv" || code == "urem" || code == "sdiv" || code == "srem") {
      Value rhs = bin.getRhs();
      bool knownNonzero = false;
      if (auto c = rhs.getDefiningOp<ac::BitsConstantOp>()) {
        auto num = ac::directBitsConstantInteger(c.getValue());
        knownNonzero = num && num.getCanonicalValue() != "0";
      } else if (auto c4 = rhs.getDefiningOp<ac::BitsConstant4Op>()) {
        StringRef pat = c4.getPattern();
        knownNonzero =
            !pat.contains('x') && !pat.contains('z') && pat.contains('1');
      }
      if (!knownNonzero)
        return false;
    }
  }
  return true;
}

SmallVector<unsigned>
BehavioralEmitter::sortedValueLeaves(const gfir::StructuredDefinition &def,
                                     Value v) const {
  auto found = def.valueWires.find(v);
  if (found == def.valueWires.end() || found->second.empty())
    return {};
  SmallVector<unsigned> leaves(found->second.begin(), found->second.end());
  llvm::sort(leaves, [&](unsigned a, unsigned b) {
    return def.wires[a].low > def.wires[b].low;
  });
  return leaves;
}

FailureOr<std::string>
BehavioralEmitter::smtStructOrBitOp(Operation &op, ArrayRef<std::string> args) {
  auto resW = analysis.getPackedWidth(op.getResult(0).getType(), {}, &op);
  if (failed(resW))
    return failure();
  if (isa<ac::StructCreateOp>(op)) {
    if (args.empty())
      return failure();
    std::string acc = args.front();
    for (const auto &a : args.drop_front())
      acc = "(concat " + acc + " " + a + ")";
    return acc;
  }
  if (auto sg = dyn_cast<ac::StructGetOp>(op)) {
    if (args.empty())
      return failure();
    auto low = fieldOffset(sg);
    if (failed(low))
      return failure();
    return "((_ extract " + std::to_string(*low + *resW - 1) + " " +
           std::to_string(*low) + ") " + args.front() + ")";
  }
  return smtBitExpression(&op, static_cast<unsigned>(*resW), args);
}

FailureOr<std::string> BehavioralEmitter::smtBitExpression(
    Operation *op, unsigned bitWidth, ArrayRef<std::string> args) {
  if (auto constant = dyn_cast<ac::BitsConstant4Op>(op)) {
    StringRef pat = constant.getPattern();
    if (pat.contains('x') || pat.contains('z'))
      return failure();
    return "#b" + pat.str();
  }
  if (auto constant = dyn_cast<ac::BitsConstantOp>(op)) {
    auto number = integer(constant.getValue(), analysis, op);
    if (failed(number))
      return failure();
    return smtBvConst(number->zextOrTrunc(bitWidth));
  }
  if (isa<ac::BitsUnaryOp>(op))
    return "(bvnot " + args.front() + ")";
  if (auto binary = dyn_cast<ac::BitsBinaryOp>(op)) {
    StringRef code = binary.getOpcode();
    if (code == "and")
      return "(bvand " + args[0] + " " + args[1] + ")";
    if (code == "or")
      return "(bvor " + args[0] + " " + args[1] + ")";
    if (code == "xor")
      return "(bvxor " + args[0] + " " + args[1] + ")";
    if (code == "add" || code == "sub" || code == "mul" || code == "udiv" ||
        code == "urem")
      return "(bv" + code.str() + " " + args[0] + " " + args[1] + ")";
    if (code == "shl" || code == "lshr" || code == "ashr") {
      auto rhsW = analysis.getPackedWidth(op->getOperand(1).getType(), {}, op);
      if (failed(rhsW))
        return failure();
      std::string amt = smtNormalizeShift(args[1], *rhsW, bitWidth);
      return "(bv" + code.str() + " " + args[0] + " " + amt + ")";
    }
    return failure();
  }
  if (auto cmp = dyn_cast<ac::BitsCompareOp>(op)) {
    StringRef pred = cmp.getPredicate();
    if (pred == "eq" || pred == "case_eq")
      return "(ite (= " + args[0] + " " + args[1] + ") #b1 #b0)";
    if (pred == "ne")
      return "(ite (distinct " + args[0] + " " + args[1] + ") #b1 #b0)";
    if (pred == "ult" || pred == "ule" || pred == "ugt" || pred == "uge" ||
        pred == "slt" || pred == "sle" || pred == "sgt" || pred == "sge")
      return "(ite (bv" + pred.str() + " " + args[0] + " " + args[1] +
             ") #b1 #b0)";
    return failure();
  }
  if (auto sel = dyn_cast<ac::BitsSelectOp>(op)) {
    if (sel.getTrueValue() == sel.getFalseValue())
      return args[1];
    return "(ite (= " + args[0] + " #b1) " + args[1] + " " + args[2] + ")";
  }
  if (isa<ac::BitsConcatOp>(op)) {
    std::string acc = args.front();
    for (const auto &next : args.drop_front())
      acc = "(concat " + acc + " " + next + ")";
    return acc;
  }
  if (auto extract = dyn_cast<ac::BitsExtractOp>(op)) {
    auto low = integer(extract.getLow(), analysis, op);
    if (failed(low))
      return failure();
    unsigned lo = low->getZExtValue();
    unsigned hi = lo + bitWidth - 1;
    return "((_ extract " + std::to_string(hi) + " " + std::to_string(lo) +
           ") " + args.front() + ")";
  }
  if (auto resize = dyn_cast<ac::BitsResizeOp>(op)) {
    auto inW =
        analysis.getPackedWidth(resize.getInput().getType(), {}, resize);
    if (failed(inW))
      return failure();
    if (resize.getMode() == "trunc")
      return "((_ extract " + std::to_string(bitWidth - 1) + " 0) " +
             args.front() + ")";
    if (resize.getMode() == "zext")
      return "((_ zero_extend " + std::to_string(bitWidth - *inW) + ") " +
             args.front() + ")";
    if (resize.getMode() == "sext")
      return "((_ sign_extend " + std::to_string(bitWidth - *inW) + ") " +
             args.front() + ")";
    return failure();
  }
  return failure();
}

std::optional<llvm::APInt> BehavioralEmitter::evaluateConstantValue(Value val) {
  auto *op = val.getDefiningOp();
  if (!op)
    return std::nullopt;
  auto widthOr = analysis.getPackedWidth(val.getType(), {}, op);
  if (failed(widthOr) || *widthOr == 0 || *widthOr > 4096)
    return std::nullopt;
  unsigned width = static_cast<unsigned>(*widthOr);
  if (auto c = dyn_cast<ac::BitsConstantOp>(op)) {
    auto num = integer(c.getValue(), analysis, op);
    if (failed(num))
      return std::nullopt;
    return num->zextOrTrunc(width);
  }
  if (auto c4 = dyn_cast<ac::BitsConstant4Op>(op)) {
    StringRef pat = c4.getPattern();
    if (pat.contains('x') || pat.contains('z'))
      return std::nullopt;
    return llvm::APInt(width, pat, 2);
  }
  if (isa<ac::TableSplatOp>(op)) {
    auto elem = evaluateConstantValue(op->getOperand(0));
    if (!elem)
      return std::nullopt;
    if (elem->isZero())
      return llvm::APInt::getZero(width);
    return std::nullopt;
  }
  if (isa<ac::StructCreateOp, ac::BitsConcatOp>(op)) {
    llvm::APInt acc(width, 0);
    unsigned offset = width;
    for (Value operand : op->getOperands()) {
      auto sub = evaluateConstantValue(operand);
      if (!sub)
        return std::nullopt;
      offset -= sub->getBitWidth();
      acc.insertBits(*sub, offset);
    }
    return acc;
  }
  return std::nullopt;
}

bool BehavioralEmitter::tryPlanCombQuiescence(
    unsigned modIdx, const SmallVector<llvm::BitVector> &zeroAtResetInputs) {
  const auto &def = program.definitions[modIdx];
  if (!singleEdgeRootEligible || modIdx == program.rootIndex ||
      !privatePreparation.test(modIdx) || !def.clocked ||
      needsDomain(*def.clocked) || !def.clockedCalls.empty() ||
      def.hasChecks() || hasAssertions(def) || hasObservations(def) ||
      !def.inputAvailability.empty() || !def.outputAvailability.empty() ||
      !def.fieldOutputs.empty() || wholeInput(def) ||
      def.preparationInputs.size() < 2)
    return false;
  const auto &plan = *def.clocked;
  if (!plan.variables.empty() || !plan.fifos.empty() || !plan.memories.empty() ||
      plan.rules.size() != 1)
    return false;
  const auto &rule = plan.rules.front();
  if (rule.sampled || !rule.requirements.empty() ||
      !rule.guardCaptures.empty() || !rule.assertions.empty() ||
      !rule.observations.empty() || rule.afterSnapshot)
    return false;
  for (unsigned inWire : def.preparationInputs)
    if (!isa<ac::BitsType>(def.wires[inWire].type))
      return false;

  // Encode the combinational rule body + module output graph into QF_BV for
  // two input assignments (copy 0 and copy 1) to run Z3 don't-care proofs.
  auto ruleOp = rule.operation;
  Block &ruleBody = ruleOp.getBody().front();
  for (Operation &op : ruleBody) {
    if (isa<gfir::YieldOp, ac::StructCreateOp, ac::StructGetOp>(op))
      continue;
    if (!isTwoStateQfBvBitOp(&op))
      return false;
  }

  // Helper to flatten any Value inside ruleBody into packed SMT bit-vector expr.
  auto buildCopy = [&](unsigned copyId, llvm::raw_ostream &smt,
                       SmallVectorImpl<std::string> &outTerms) -> LogicalResult {
    std::string pfx = "c" + std::to_string(copyId) + "_";
    SmallVector<std::string> wireTerms(def.wires.size());
    for (unsigned inWire : def.preparationInputs) {
      unsigned w = def.wires[inWire].width;
      std::string sym = pfx + "in_" + std::to_string(inWire);
      smt << "(declare-const " << sym << " (_ BitVec " << w << "))\n";
      wireTerms[inWire] = sym;
    }
    for (auto [wIdx, w] : llvm::enumerate(def.wires)) {
      if (wireTerms[wIdx].empty() && isa<BlockArgument>(w.endpoint.value) &&
          w.width > 0)
        wireTerms[wIdx] = "#b" + std::string(w.width, '0');
    }

    auto valuePackedTerm =
        [&](Value v, const llvm::DenseMap<Value, std::string> *localMap)
        -> FailureOr<std::string> {
      if (localMap) {
        auto it = localMap->find(v);
        if (it != localMap->end())
          return it->second;
      }
      SmallVector<unsigned> leaves = sortedValueLeaves(def, v);
      if (leaves.empty())
        return failure();
      std::string acc;
      for (unsigned leaf : leaves) {
        if (wireTerms[leaf].empty()) {
          if (isa<BlockArgument>(v))
            wireTerms[leaf] = "#b" + std::string(def.wires[leaf].width, '0');
          else
            return failure();
        }
        acc = acc.empty() ? wireTerms[leaf]
                          : "(concat " + acc + " " + wireTerms[leaf] + ")";
      }
      return acc;
    };

    SmallVector<std::string> ruleResTerms;
    auto evalRule = [&]() -> LogicalResult {
      llvm::DenseMap<Value, std::string> local;
      for (auto [arg, cap] :
           llvm::zip_equal(ruleBody.getArguments(), ruleOp.getCaptures())) {
        auto capTerm = valuePackedTerm(cap, nullptr);
        if (failed(capTerm))
          return failure();
        local.try_emplace(arg, std::move(*capTerm));
      }
      unsigned tmpIdx = 0;
      for (Operation &op : ruleBody) {
        if (auto yield = dyn_cast<gfir::YieldOp>(op)) {
          for (Value rv : yield.getValues()) {
            auto t = valuePackedTerm(rv, &local);
            if (failed(t))
              return failure();
            ruleResTerms.push_back(std::move(*t));
          }
          break;
        }
        SmallVector<std::string> opArgs;
        for (Value operand : op.getOperands()) {
          auto t = valuePackedTerm(operand, &local);
          if (failed(t))
            return failure();
          opArgs.push_back(std::move(*t));
        }
        Value res = op.getResult(0);
        auto resW = analysis.getPackedWidth(res.getType(), {}, &op);
        auto expr = smtStructOrBitOp(op, opArgs);
        if (failed(resW) || failed(expr))
          return failure();
        std::string letName = pfx + "r_" + std::to_string(tmpIdx++);
        smt << "(define-fun " << letName << " () (_ BitVec " << *resW << ") "
            << *expr << ")\n";
        local.try_emplace(res, std::move(letName));
      }
      return success();
    };

    for (unsigned node : def.order) {
      if (node == def.wires.size()) {
        if (failed(evalRule()))
          return failure();
        continue;
      }
      if (node > def.wires.size())
        return failure();
      if (!wireTerms[node].empty())
        continue;
      const auto &wire = def.wires[node];
      if (isa<BlockArgument>(wire.endpoint.value))
        continue;
      std::string expr;
      if (wire.ruleResult) {
        auto [rIdx, resOrd] = *wire.ruleResult;
        if (rIdx != 0 || resOrd >= ruleResTerms.size())
          return failure();
        auto resType = ruleOp.getFunctionType().getResult(resOrd);
        auto fullW = analysis.getPackedWidth(resType, {}, ruleOp);
        if (failed(fullW))
          return failure();
        if (*fullW == wire.width && wire.low == 0)
          expr = ruleResTerms[resOrd];
        else
          expr = "((_ extract " + std::to_string(wire.low + wire.width - 1) +
                 " " + std::to_string(wire.low) + ") " + ruleResTerms[resOrd] +
                 ")";
      } else {
        auto *op = wire.endpoint.value.getDefiningOp();
        if (!op)
          return failure();
        if (isa<ac::StructCreateOp, ac::StructGetOp>(op)) {
          if (wire.dependencies.size() != 1)
            return failure();
          expr = wireTerms[wire.dependencies.front()];
        } else {
          SmallVector<std::string> args;
          for (unsigned dep : wire.dependencies) {
            if (wireTerms[dep].empty())
              return failure();
            args.push_back(wireTerms[dep]);
          }
          auto bitExpr = smtBitExpression(op, wire.width, args);
          if (failed(bitExpr))
            return failure();
          expr = std::move(*bitExpr);
        }
      }
      std::string wSym = pfx + "w_" + std::to_string(node);
      smt << "(define-fun " << wSym << " () (_ BitVec " << wire.width << ") "
          << expr << ")\n";
      wireTerms[node] = std::move(wSym);
    }

    for (const auto &out : def.outputs) {
      if (!out.requiresPreparation)
        continue;
      if (wireTerms[out.wire].empty())
        return failure();
      outTerms.push_back(wireTerms[out.wire]);
    }
    return outTerms.empty() ? failure() : success();
  };

  SmallVector<unsigned> zeroGuards, candidates;
  for (unsigned inWire : def.preparationInputs) {
    if (def.wires[inWire].width == 1 && zeroAtResetInputs[modIdx].test(inWire))
      zeroGuards.push_back(inWire);
    else
      candidates.push_back(inWire);
  }

  CombQuiescencePlan cplan;
  cplan.exactMemo = !memoizedRules.test(modIdx);
  if (!zeroGuards.empty() && !candidates.empty()) {
    std::string smtText;
    llvm::raw_string_ostream smt(smtText);
    smt << "(set-logic QF_BV)\n";
    SmallVector<std::string> outs0, outs1;
    if (succeeded(buildCopy(0, smt, outs0)) &&
        succeeded(buildCopy(1, smt, outs1)) && outs0.size() == outs1.size()) {
      for (unsigned g : zeroGuards)
        smt << "(assert (= c0_in_" << g << " #b0))\n"
            << "(assert (= c1_in_" << g << " #b0))\n";
      smt << "(define-fun outs_differ () Bool (or";
      for (auto [o0, o1] : llvm::zip_equal(outs0, outs1))
        smt << " (distinct " << o0 << " " << o1 << ")";
      smt << "))\n";
      for (unsigned target : candidates) {
        smt << "(push 1)\n";
        for (unsigned other : candidates)
          if (other != target)
            smt << "(assert (= c0_in_" << other << " c1_in_" << other << "))\n";
        smt << "(assert outs_differ)\n(check-sat)\n(pop 1)\n";
      }
      SmallVector<std::string> answers;
      if (runZ3Script(smt.str(), answers) &&
          answers.size() == candidates.size()) {
        SmallVector<unsigned> relevant;
        for (auto [cand, ans] : llvm::zip_equal(candidates, answers))
          if (ans != "unsat")
            relevant.push_back(cand);
        if (relevant.size() < candidates.size()) {
          // Greedy Z3 guard minimization: drop any 1-bit reset-zero guard that
          // is not required to preserve the don't-care independence of
          // (candidates \ relevant), e.g., when input valid strobes = 0 alone
          // force all outputs to idle regardless of domain-active flags.
          SmallVector<unsigned> activeGuards(zeroGuards.begin(),
                                             zeroGuards.end());
          if (activeGuards.size() > 1) {
            std::string minText;
            llvm::raw_string_ostream minSmt(minText);
            minSmt << "(set-logic QF_BV)\n";
            SmallVector<std::string> mo0, mo1;
            (void)buildCopy(0, minSmt, mo0);
            (void)buildCopy(1, minSmt, mo1);
            for (unsigned r : relevant)
              minSmt << "(assert (= c0_in_" << r << " c1_in_" << r << "))\n";
            minSmt << "(assert (or";
            for (auto [o0, o1] : llvm::zip_equal(mo0, mo1))
              minSmt << " (distinct " << o0 << " " << o1 << ")";
            minSmt << "))\n";
            for (unsigned dropIdx = 0; dropIdx < activeGuards.size();
                 ++dropIdx) {
              minSmt << "(push 1)\n";
              for (unsigned k = 0; k < activeGuards.size(); ++k) {
                if (k == dropIdx)
                  continue;
                unsigned g = activeGuards[k];
                minSmt << "(assert (= c0_in_" << g << " #b0))\n"
                       << "(assert (= c1_in_" << g << " #b0))\n";
              }
              minSmt << "(check-sat)\n(pop 1)\n";
            }
            SmallVector<std::string> minAns;
            if (runZ3Script(minSmt.str(), minAns) &&
                minAns.size() == activeGuards.size()) {
              // Drop guards sequentially, re-verifying if more than one drops.
              SmallVector<unsigned> kept;
              for (unsigned k = 0; k < activeGuards.size(); ++k) {
                if (minAns[k] == "unsat" && kept.size() + (activeGuards.size() - 1 - k) >= 1) {
                  // Verify dropping activeGuards[k] given already-dropped guards.
                  SmallVector<unsigned> trial(kept.begin(), kept.end());
                  for (unsigned j = k + 1; j < activeGuards.size(); ++j)
                    trial.push_back(activeGuards[j]);
                  std::string chkText;
                  llvm::raw_string_ostream chk(chkText);
                  chk << "(set-logic QF_BV)\n";
                  SmallVector<std::string> to0, to1;
                  (void)buildCopy(0, chk, to0);
                  (void)buildCopy(1, chk, to1);
                  for (unsigned g : trial)
                    chk << "(assert (= c0_in_" << g << " #b0))\n"
                        << "(assert (= c1_in_" << g << " #b0))\n";
                  for (unsigned r : relevant)
                    chk << "(assert (= c0_in_" << r << " c1_in_" << r << "))\n";
                  chk << "(assert (or";
                  for (auto [o0, o1] : llvm::zip_equal(to0, to1))
                    chk << " (distinct " << o0 << " " << o1 << ")";
                  chk << "))\n(check-sat)\n";
                  SmallVector<std::string> chkAns;
                  if (runZ3Script(chk.str(), chkAns) && chkAns.size() == 1 &&
                      chkAns.front() == "unsat")
                    continue;
                }
                kept.push_back(activeGuards[k]);
              }
              activeGuards = std::move(kept);
            }
          }

          // Discharge joint soundness certificate with Z3.
          std::string certText;
          llvm::raw_string_ostream cert(certText);
          cert << "(set-logic QF_BV)\n";
          SmallVector<std::string> co0, co1;
          (void)buildCopy(0, cert, co0);
          (void)buildCopy(1, cert, co1);
          for (unsigned g : activeGuards)
            cert << "(assert (= c0_in_" << g << " #b0))\n"
                 << "(assert (= c1_in_" << g << " #b0))\n";
          for (unsigned r : relevant)
            cert << "(assert (= c0_in_" << r << " c1_in_" << r << "))\n";
          cert << "(assert (or";
          for (auto [o0, o1] : llvm::zip_equal(co0, co1))
            cert << " (distinct " << o0 << " " << o1 << ")";
          cert << "))\n(check-sat)\n";
          SmallVector<std::string> certAns;
          if (runZ3Script(cert.str(), certAns) && certAns.size() == 1 &&
              certAns.front() == "unsat") {
            cplan.hasIdleDontCare = true;
            cplan.zeroGuardInputs = std::move(activeGuards);
            cplan.relevantInputs = std::move(relevant);
          }
        }
      }
    }
  }

  if (!cplan.hasIdleDontCare && !cplan.exactMemo)
    return false;
  combQuiescentPlans.try_emplace(modIdx, std::move(cplan));
  return true;
}

void BehavioralEmitter::planNonRisingAndQuiescence() {
  const auto count = program.definitions.size();
  canSyncClockLow.resize(count);
  nonRisingElidable.resize(count);
  dirtyTrackable.resize(count);
  statefulQuiescent.resize(count);

  const auto &rootDef = program.definitions[program.rootIndex];
  auto rootOp = program.root;
  const bool system = rootOp.getKind() == "system";
  const char *disableLowEnv = std::getenv("PYC_DISABLE_LOW_ELISION");
  const bool disableLow = disableLowEnv && StringRef(disableLowEnv) == "1";
  const char *disableQuiescenceEnv = std::getenv("PYC_DISABLE_QUIESCENCE");
  const bool disableQuiescence =
      disableQuiescenceEnv && StringRef(disableQuiescenceEnv) == "1";
  singleEdgeRootEligible =
      !disableLow && isClocked(rootDef) && !system && !observedReplay &&
      !hasFifoReplay(rootDef) &&
      llvm::none_of(program.definitions, [](const auto &module) {
        return module.explicitDomains ||
               llvm::any_of(module.clockedCalls, [](const auto &call) {
                 return call.domainInputs.has_value();
               });
      });
  if (!singleEdgeRootEligible)
    return;

  for (unsigned idx = 0; idx < count; ++idx) {
    const auto &def = program.definitions[idx];
    if (!isClocked(def) || def.hasChecks() || hasAssertions(def) ||
        hasObservations(def) || !def.inputAvailability.empty() ||
        !def.outputAvailability.empty() || !def.fieldOutputs.empty() ||
        hasIncomingWrites(def) || !def.childStates.empty() ||
        nativeTables.contains(def.module))
      continue;
    if (def.clocked) {
      const auto &plan = *def.clocked;
      if (llvm::any_of(plan.memories,
                       [](const auto &m) { return m.asynchronous(); }))
        continue;
    }
    if (llvm::all_of(def.clockedCalls, [&](const auto &c) {
          return canSyncClockLow.test(c.definition);
        }))
      canSyncClockLow.set(idx);

    if (llvm::any_of(def.outputs,
                     [](const auto &o) { return o.requiresPreparation; }))
      continue;
    if (def.clocked &&
        llvm::any_of(def.clocked->rules,
                     [](const auto &r) { return !r.resultUses.empty(); }))
      continue;
    if (!llvm::all_of(def.clockedCalls, [&](const auto &c) {
          return nonRisingElidable.test(c.definition);
        }))
      continue;
    nonRisingElidable.set(idx);

    if (disableQuiescence)
      continue;

    if (memoizedRules.test(idx) || knownRecord(def) ||
        nativeTables.contains(def.module) || wholeInput(def))
      continue;
    if (def.clocked) {
      const auto &plan = *def.clocked;
      if (!plan.memories.empty() ||
          llvm::any_of(plan.fifos, [](const auto &f) { return f.latency != 1; }))
        continue;
    }
    if (!llvm::all_of(def.clockedCalls, [&](const auto &c) {
          return dirtyTrackable.test(c.definition);
        }))
      continue;
    dirtyTrackable.set(idx);

    if (idx == program.rootIndex || !privatePreparation.test(idx) ||
        configuresBatches.test(idx) || !preparationBatches[idx].empty())
      continue;
    uint64_t inputWords = 0;
    bool scalarOnly = true;
    for (unsigned inWire : def.preparationInputs) {
      const auto &w = def.wires[inWire];
      if (!isa<ac::BitsType>(w.type)) {
        scalarOnly = false;
        break;
      }
      inputWords += (w.width + 63) / 64;
    }
    if (!scalarOnly || inputWords > 64)
      continue;
    const bool worthwhile =
        !def.clockedCalls.empty() ||
        (def.clocked && (!def.clocked->fifos.empty() || def.wires.size() >= 12));
    if (worthwhile)
      statefulQuiescent.set(idx);
  }

  if (disableQuiescence)
    return;

  // Approximate reset-initial 1-bit values top-down to identify 0-at-idle
  // control pins for Z3 combinational don't-care proofs.
  SmallVector<SmallVector<std::optional<llvm::APInt>>> resetWires(count);
  SmallVector<llvm::BitVector> zeroAtResetInputs(count);
  for (unsigned idx = 0; idx < count; ++idx) {
    resetWires[idx].resize(program.definitions[idx].wires.size());
    zeroAtResetInputs[idx].resize(program.definitions[idx].wires.size(), true);
  }
  // Root inputs default to 0 at idle reset.
  for (auto [wIdx, w] : llvm::enumerate(rootDef.wires))
    if (isa<BlockArgument>(w.endpoint.value) && isa<ac::BitsType>(w.type))
      resetWires[program.rootIndex][wIdx] = llvm::APInt::getZero(w.width);

  auto isZeroInitialized = [&](auto &self, Value val) -> bool {
    auto *op = val.getDefiningOp();
    if (!op)
      return false;
    if (isa<ac::TableSplatOp>(op))
      return self(self, op->getOperand(0));
    if (isa<ac::StructCreateOp, ac::BitsConcatOp>(op))
      return llvm::all_of(op->getOperands(),
                          [&](Value sub) { return self(self, sub); });
    auto cv = evaluateConstantValue(val);
    return cv.has_value() && cv->isZero();
  };

  auto evalModuleReset = [&](auto &self, unsigned idx) -> void {
    const auto &def = program.definitions[idx];
    auto &vals = resetWires[idx];
    for (unsigned node : def.order) {
      if (node >= def.wires.size())
        continue;
      if (vals[node].has_value())
        continue;
      const auto &w = def.wires[node];
      if (!isa<ac::BitsType>(w.type) || w.width == 0 || w.width > 512)
        continue;
      if (w.state && def.clocked) {
        auto varOp = def.clocked->variables[*w.state];
        if (isZeroInitialized(isZeroInitialized, varOp.getInitial())) {
          vals[node] = llvm::APInt::getZero(w.width);
          continue;
        }
        auto initVal = evaluateConstantValue(varOp.getInitial());
        if (initVal && w.low + w.width <= initVal->getBitWidth())
          vals[node] = initVal->extractBits(w.width, w.low);
        continue;
      }
      if (auto get = dyn_cast_or_null<ac::TableGetOp>(
              w.endpoint.value.getDefiningOp())) {
        unsigned ord = cast<OpResult>(w.endpoint.value).getResultNumber();
        if (ord == 0) {
          auto tblWires = def.valueWires.find(get.getInput());
          if (tblWires != def.valueWires.end() && !tblWires->second.empty()) {
            const auto &tw = def.wires[tblWires->second.front()];
            if (tw.state && def.clocked) {
              auto twVar = def.clocked->variables[*tw.state];
              if (isZeroInitialized(isZeroInitialized, twVar.getInitial())) {
                vals[node] = llvm::APInt::getZero(w.width);
                continue;
              }
            }
          }
        }
      }
      if (w.fifoQuery) {
        auto q = w.fifoQuery->second;
        if (q == gfir::StructuredFifoQuery::Valid ||
            q == gfir::StructuredFifoQuery::Data)
          vals[node] = llvm::APInt::getZero(w.width);
        else if (q == gfir::StructuredFifoQuery::Ready)
          vals[node] = llvm::APInt(1, 1);
        continue;
      }
      auto *op = w.endpoint.value.getDefiningOp();
      if (!op)
        continue;
      if (auto c = dyn_cast<ac::BitsConstantOp>(op)) {
        if (auto n = integer(c.getValue(), analysis, op); succeeded(n))
          vals[node] = n->zextOrTrunc(w.width);
      } else if (auto c4 = dyn_cast<ac::BitsConstant4Op>(op)) {
        if (!c4.getPattern().contains('x') && !c4.getPattern().contains('z'))
          vals[node] = llvm::APInt(w.width, c4.getPattern(), 2);
      } else if (isa<ac::StructCreateOp, ac::StructGetOp>(op) &&
                 w.dependencies.size() == 1) {
        vals[node] = vals[w.dependencies.front()];
      } else if (isa<ac::BitsUnaryOp>(op) && w.dependencies.size() == 1 &&
                 vals[w.dependencies[0]]) {
        vals[node] = ~(*vals[w.dependencies[0]]);
      } else if (auto bin = dyn_cast<ac::BitsBinaryOp>(op);
                 bin && w.dependencies.size() == 2 &&
                 vals[w.dependencies[0]] && vals[w.dependencies[1]]) {
        const auto &a = *vals[w.dependencies[0]];
        const auto &b = *vals[w.dependencies[1]];
        StringRef code = bin.getOpcode();
        if (code == "and")
          vals[node] = a & b;
        else if (code == "or")
          vals[node] = a | b;
        else if (code == "xor")
          vals[node] = a ^ b;
        else if (code == "add")
          vals[node] = a + b;
        else if (code == "sub")
          vals[node] = a - b;
      } else if (auto cmp = dyn_cast<ac::BitsCompareOp>(op);
                 cmp && w.dependencies.size() == 2 &&
                 vals[w.dependencies[0]] && vals[w.dependencies[1]]) {
        const auto &a = *vals[w.dependencies[0]];
        const auto &b = *vals[w.dependencies[1]];
        StringRef p = cmp.getPredicate();
        bool r = false;
        if (p == "eq" || p == "case_eq")
          r = (a == b);
        else if (p == "ne")
          r = (a != b);
        else if (p == "ult")
          r = a.ult(b);
        else if (p == "ule")
          r = a.ule(b);
        else if (p == "ugt")
          r = a.ugt(b);
        else if (p == "uge")
          r = a.uge(b);
        else
          continue;
        vals[node] = llvm::APInt(1, r ? 1 : 0);
      } else if (isa<ac::BitsSelectOp>(op) && w.dependencies.size() == 3 &&
                 vals[w.dependencies[0]]) {
        vals[node] = vals[w.dependencies[0]]->isOne() ? vals[w.dependencies[1]]
                                                      : vals[w.dependencies[2]];
      } else if (w.call) {
        const auto &child = program.definitions[w.call->definition];
        const auto &cOut = child.outputs[w.call->output];
        if (!cOut.requiresPreparation &&
            cOut.inputs.size() == w.dependencies.size()) {
          for (auto [cIn, actual] : llvm::zip_equal(cOut.inputs, w.dependencies))
            resetWires[w.call->definition][cIn] = vals[actual];
          self(self, w.call->definition);
          vals[node] = resetWires[w.call->definition][cOut.wire];
        }
      }
    }
    for (const auto &call : def.clockedCalls) {
      const auto &child = program.definitions[call.definition];
      if (wholeInput(child))
        continue;
      for (unsigned cIn : child.preparationInputs) {
        const auto &ep = child.wires[cIn].endpoint;
        unsigned argNo = cast<BlockArgument>(ep.value).getArgNumber();
        auto callOp = call.operation;
        Value actual = callOp.getInputs()[argNo];
        const auto &leaves = def.valueWires.find(actual)->second;
        auto leaf = llvm::find_if(leaves, [&](unsigned lw) {
          return def.wires[lw].endpoint.path == ep.path;
        });
        if (leaf != leaves.end() && vals[*leaf]) {
          resetWires[call.definition][cIn] = vals[*leaf];
          if (child.wires[cIn].width == 1 && !vals[*leaf]->isZero())
            zeroAtResetInputs[call.definition].reset(cIn);
        } else {
          zeroAtResetInputs[call.definition].reset(cIn);
        }
      }
      self(self, call.definition);
    }
  };
  evalModuleReset(evalModuleReset, program.rootIndex);

  // Any 1-bit input never reached with a known 0 cannot be assumed 0-at-idle.
  for (unsigned idx = 0; idx < count; ++idx) {
    const auto &def = program.definitions[idx];
    for (unsigned inWire : def.preparationInputs)
      if (!resetWires[idx][inWire] || !resetWires[idx][inWire]->isZero())
        zeroAtResetInputs[idx].reset(inWire);
    tryPlanCombQuiescence(idx, zeroAtResetInputs);
  }
}

void BehavioralEmitter::declareQuiescenceMembers(raw_ostream &out,
                                                 unsigned index) {
  const auto &def = program.definitions[index];
  (void)def;
  if (canSyncClockLow.test(index))
    out << "  void pyc_prepare_low() noexcept;\n"
        << "  void pyc_sync_clock_low() noexcept;\n";
  if (dirtyTrackable.test(index))
    out << "  bool pyc_commit_dirty() noexcept;\n";
  if (statefulQuiescent.test(index)) {
    out << "  void pyc_invalidate_quiescence() noexcept {\n"
        << "    pyc_quiescent_ = false;\n"
        << "    pyc_armed_quiescent_ = false;\n"
        << "    pyc_clock_only_ = false;\n"
        << "    if (pyc_lazy_low_committed_) {\n"
        << "      pyc_lazy_low_committed_ = false;\n"
        << "      pyc_sync_clock_low();\n"
        << "    }\n"
        << "  }\n";
  } else if (auto it = combQuiescentPlans.find(index);
             it != combQuiescentPlans.end()) {
    out << "  void pyc_invalidate_quiescence() noexcept {\n";
    if (it->second.exactMemo)
      out << "    pyc_comb_exact_valid_ = false;\n";
    if (it->second.hasIdleDontCare)
      out << "    pyc_comb_idle_valid_ = false;\n";
    out << "  }\n";
  }
}

void BehavioralEmitter::declareQuiescencePrivateFields(raw_ostream &out,
                                                       unsigned index) {
  const auto &def = program.definitions[index];
  if (statefulQuiescent.test(index)) {
    const bool hasDom = def.clocked && needsDomain(*def.clocked);
    out << "  bool pyc_quiescent_ = false;\n"
        << "  bool pyc_armed_quiescent_ = false;\n"
        << "  bool pyc_clock_only_ = false;\n"
        << "  bool pyc_pending_clock_ = false;\n"
        << "  bool pyc_lazy_low_committed_ = false;\n"
        << "  bool pyc_was_low_prepare_ = false;\n";
    if (!hasDom)
      out << "  bool pyc_local_clock_ = false;\n"
          << "  bool pyc_next_local_clock_ = false;\n";
    for (unsigned inWire : def.preparationInputs) {
      auto ty = graphType(def.wires[inWire], tableWireTypes);
      out << "  " << ty << " pyc_prev_in_" << inWire << " = " << ty
          << "::unknown();\n";
    }
  }
  if (auto it = combQuiescentPlans.find(index); it != combQuiescentPlans.end()) {
    if (it->second.exactMemo) {
      out << "  bool pyc_comb_exact_valid_ = false;\n";
      for (unsigned inWire : def.preparationInputs) {
        auto ty = graphType(def.wires[inWire], tableWireTypes);
        out << "  " << ty << " pyc_comb_exact_" << inWire << " = " << ty
            << "::unknown();\n";
      }
    }
    if (it->second.hasIdleDontCare) {
      out << "  bool pyc_comb_idle_valid_ = false;\n";
      for (unsigned rel : it->second.relevantInputs) {
        auto ty = graphType(def.wires[rel], tableWireTypes);
        out << "  " << ty << " pyc_comb_rel_" << rel << " = " << ty
            << "::unknown();\n";
      }
    }
  }
}

LogicalResult BehavioralEmitter::emitQuiescenceMethods(raw_ostream &out,
                                                       unsigned index) {
  const auto &def = program.definitions[index];
  const auto name = moduleName(index);
  if (canSyncClockLow.test(index)) {
    out << "void " << name << "::pyc_prepare_low() noexcept {\n";
    if (stablePreparations.contains(def.module))
      out << "  pyc_pending_low = false;\n  pyc_reuse_prepared = false;\n";
    if (statefulQuiescent.test(index)) {
      out << "  pyc_was_low_prepare_ = true;\n"
          << "  pyc_armed_quiescent_ = false;\n"
          << "  if (pyc_quiescent_) {\n"
          << "    pyc_pending_clock_ = false;\n"
          << "    pyc_clock_only_ = true;\n"
          << "    return;\n"
          << "  }\n"
          << "  pyc_clock_only_ = false;\n";
      if (!(def.clocked && needsDomain(*def.clocked)))
        out << "  pyc_next_local_clock_ = false;\n";
    }
    for (const auto &call : def.clockedCalls) {
      auto member = instanceName(call.receiver);
      if (failed(member))
        return failure();
      out << "  " << *member << ".pyc_prepare_low();\n";
    }
    if (def.clocked) {
      const auto &plan = *def.clocked;
      for (const auto &fifo : plan.fifos) {
        auto member = instanceName(fifo.instance);
        if (failed(member))
          return failure();
        out << "  " << *member << ".prepareLow();\n";
      }
      for (const auto &memory : plan.memories) {
        auto member = instanceName(memory.instance);
        if (failed(member))
          return failure();
        out << "  " << *member << ".prepareLow();\n";
      }
      if (needsDomain(plan))
        out << "  pyc_domain.prepareLow();\n";
    }
    out << "}\n";

    out << "void " << name << "::pyc_sync_clock_low() noexcept {\n";
    if (stablePreparations.contains(def.module))
      out << "  pyc_pending_low = false;\n  pyc_reuse_prepared = false;\n";
    if (statefulQuiescent.test(index)) {
      out << "  if (pyc_quiescent_) {\n"
          << "    pyc_lazy_low_committed_ = true;\n"
          << "    return;\n"
          << "  }\n";
      if (!(def.clocked && needsDomain(*def.clocked)))
        out << "  pyc_local_clock_ = false;\n"
            << "  pyc_next_local_clock_ = false;\n";
    }
    for (const auto &call : def.clockedCalls) {
      auto member = instanceName(call.receiver);
      if (failed(member))
        return failure();
      out << "  " << *member << ".pyc_sync_clock_low();\n";
    }
    if (def.clocked) {
      const auto &plan = *def.clocked;
      for (const auto &fifo : plan.fifos) {
        auto member = instanceName(fifo.instance);
        if (failed(member))
          return failure();
        out << "  " << *member << ".syncClockLow();\n";
      }
      for (const auto &memory : plan.memories) {
        auto member = instanceName(memory.instance);
        if (failed(member))
          return failure();
        out << "  " << *member << ".syncClockLow();\n";
      }
      if (needsDomain(plan))
        out << "  pyc_domain.syncClockLow();\n";
    }
    out << "}\n";
  }

  if (dirtyTrackable.test(index)) {
    const bool sq = statefulQuiescent.test(index);
    const bool hasDom = def.clocked && needsDomain(*def.clocked);
    out << "bool " << name << "::pyc_commit_dirty() noexcept {\n";
    if (sq) {
      out << "  if (pyc_clock_only_) {\n"
          << "    pyc_clock_only_ = false;\n"
          << "    pyc_lazy_low_committed_ = !pyc_pending_clock_;\n";
      if (!hasDom)
        out << "    pyc_local_clock_ = pyc_pending_clock_;\n";
      out << "    return false;\n"
          << "  }\n";
      if (!hasDom)
        out << "  pyc_local_clock_ = pyc_next_local_clock_;\n";
    }
    out << "  bool pyc_dirty = false;\n";
    for (const auto &call : def.clockedCalls) {
      auto member = instanceName(call.receiver);
      if (failed(member))
        return failure();
      out << "  pyc_dirty |= " << *member << ".pyc_commit_dirty();\n";
    }
    if (def.clocked) {
      const auto &plan = *def.clocked;
      for (const auto &fifo : plan.fifos) {
        auto member = instanceName(fifo.instance);
        if (failed(member))
          return failure();
        out << "  pyc_dirty |= " << *member << ".commitDirty();\n";
      }
      if (needsDomain(plan)) {
        out << "  if (pyc_domain.commit()) {\n";
        for (unsigned s = 0; s < plan.variables.size(); ++s)
          out << "    pyc_dirty |= " << stateName(s) << ".commitDirty();\n";
        out << "  }\n";
      }
    }
    if (sq) {
      out << "  if (!pyc_dirty && pyc_armed_quiescent_) {\n"
          << "    pyc_quiescent_ = true;\n"
          << "    pyc_lazy_low_committed_ = false;\n"
          << "  } else if (pyc_dirty || !pyc_was_low_prepare_) {\n"
          << "    pyc_quiescent_ = false;\n"
          << "  }\n"
          << "  pyc_armed_quiescent_ = false;\n"
          << "  pyc_was_low_prepare_ = false;\n";
    }
    out << "  return pyc_dirty;\n}\n";
  }
  return success();
}

LogicalResult BehavioralEmitter::emitQuiescenceEntryFastPath(
    raw_ostream &out, unsigned module, ArrayRef<unsigned> fullNeeded) {
  const auto &def = program.definitions[module];

  // Case 1: Pure combinational prepared-rule module (e.g. Z3-certified don't-care + exact memo).
  if (auto it = combQuiescentPlans.find(module);
      it != combQuiescentPlans.end()) {
    const auto &cplan = it->second;
    if (cplan.hasIdleDontCare) {
      out << "    const bool pyc_all_in_known = ";
      if (def.preparationInputs.empty()) {
        out << "true;\n";
      } else {
        llvm::interleave(
            def.preparationInputs, out,
            [&](unsigned w) { out << wireName(w) << ".isFullyKnown()"; },
            " && ");
        out << ";\n";
      }
      out << "    const bool pyc_idle_guards_zero = pyc_all_in_known";
      for (unsigned g : cplan.zeroGuardInputs)
        out << " && !" << wireName(g) << ".value().toBool()";
      out << ";\n"
          << "    if (pyc_idle_guards_zero && pyc_comb_idle_valid_";
      for (unsigned rel : cplan.relevantInputs)
        out << " && pyc_behavior::sameMasks(" << wireName(rel)
            << ", pyc_comb_rel_" << rel << ")";
      out << ") {\n";
      if (cplan.exactMemo)
        out << "      pyc_comb_exact_valid_ = false;\n";
      out << "      return;\n    }\n";
    }
    if (cplan.exactMemo && !def.preparationInputs.empty()) {
      out << "    if (pyc_comb_exact_valid_";
      for (unsigned w : def.preparationInputs)
        out << " && pyc_behavior::sameMasks(" << wireName(w)
            << ", pyc_comb_exact_" << w << ")";
      out << ") {\n      return;\n    }\n";
    }
    return success();
  }

  // Case 2: Non-rising elidable module (possibly also statefulQuiescent).
  if (nonRisingElidable.test(module) &&
      (module != program.rootIndex || rootSampleOutputs.none())) {
    out << "    if (!gfsim::singleEdgeSamples && pyc_clock.isFullyKnown() && "
           "!pyc_clock.value().toBool()) {\n"
        << "      pyc_prepare_low();\n"
        << "      return;\n"
        << "    }\n";
    if (statefulQuiescent.test(module)) {
      const bool hasDom = def.clocked && needsDomain(*def.clocked);
      out << "    const bool pyc_q_clk1 = pyc_clock.isFullyKnown() && "
             "pyc_clock.value().toBool();\n"
          << "    const bool pyc_q_rst0 = pyc_reset.isFullyKnown() && "
             "!pyc_reset.value().toBool();\n"
          << "    if (pyc_quiescent_ && pyc_q_clk1 && pyc_q_rst0 && "
             "(gfsim::singleEdgeSamples || pyc_lazy_low_committed_)";
      for (unsigned w : def.preparationInputs)
        out << "\n        && pyc_behavior::sameMasks(" << wireName(w)
            << ", pyc_prev_in_" << w << ")";
      out << ") {\n"
          << "      pyc_pending_clock_ = true;\n"
          << "      pyc_clock_only_ = true;\n"
          << "      return;\n"
          << "    }\n"
          << "    pyc_quiescent_ = false;\n"
          << "    pyc_clock_only_ = false;\n"
          << "    pyc_was_low_prepare_ = false;\n"
          << "    if (pyc_lazy_low_committed_) {\n"
          << "      pyc_lazy_low_committed_ = false;\n"
          << "      pyc_sync_clock_low();\n"
          << "    }\n";
      if (!hasDom)
        out << "    const bool pyc_q_active_rising = pyc_q_clk1 && pyc_q_rst0 "
               "&& (gfsim::singleEdgeSamples || !pyc_local_clock_);\n"
            << "    if (pyc_clock.isFullyKnown()) pyc_next_local_clock_ = "
               "pyc_clock.value().toBool();\n";
    }
    return success();
  }

  // Case 3: Mixed container module on a known-low clock: evaluate only
  // combinational prepared outputs and children whose prepared outputs feed
  // them, while invoking pyc_prepare_low() on all remaining children and FIFOs.
  if (singleEdgeRootEligible && !def.hasChecks() && !hasAssertions(def) &&
      !hasObservations(def) && def.outputAvailability.empty() &&
      def.fieldOutputs.empty() && def.inputAvailability.empty() &&
      !hasIncomingWrites(def) && def.childStates.empty() &&
      !memoizedRules.test(module) && !knownRecord(def) &&
      !nativeTables.contains(def.module) &&
      (!def.clocked ||
       llvm::none_of(def.clocked->memories,
                     [](const auto &m) { return m.asynchronous(); }))) {
    const bool hasElidableChild = llvm::any_of(
        def.clockedCalls,
        [&](const auto &c) { return canSyncClockLow.test(c.definition); });
    const bool hasElidableFifoOrRule =
        def.clocked &&
        (!def.clocked->fifos.empty() || !def.clocked->memories.empty() ||
         llvm::any_of(def.clocked->rules,
                      [](const auto &r) { return r.resultUses.empty(); }));
    if (hasElidableChild || hasElidableFifoOrRule) {
      const auto &wide = wholeOutputs[module];
      SmallVector<unsigned> lowNeeded;
      auto pushUniqueLow = [&](unsigned node) {
        if (!llvm::is_contained(lowNeeded, node))
          lowNeeded.push_back(node);
      };
      for (auto [idx, output] : llvm::enumerate(def.outputs)) {
        if (!output.requiresPreparation)
          continue;
        if (!wide.contains(output.port.port) &&
            !snapshotFields[module].contains(idx)) {
          pushUniqueLow(output.wire);
          continue;
        }
        const auto sub = wireClosure(def, {output.wire});
        for (unsigned wIdx : sub.set_bits()) {
          if (wIdx >= def.wires.size())
            continue;
          const auto &sw = def.wires[wIdx];
          if (sw.ruleResult)
            pushUniqueLow(def.wires.size() + sw.ruleResult->first);
          if (sw.call) {
            for (auto [cIdx, call] : llvm::enumerate(def.clockedCalls))
              if (call.receiver == sw.call->receiver)
                pushUniqueLow(def.firstClockedCallNode() + cIdx);
          }
        }
      }
      if (module == program.rootIndex)
        for (unsigned idx : rootSampleOutputs.set_bits())
          lowNeeded.push_back(def.outputs[idx].wire);
      if (def.clocked) {
        for (auto [rIdx, rule] : llvm::enumerate(def.clocked->rules))
          if (!rule.resultUses.empty())
            lowNeeded.push_back(def.wires.size() + rIdx);
      }
      for (auto [cIdx, call] : llvm::enumerate(def.clockedCalls))
        if (!canSyncClockLow.test(call.definition))
          lowNeeded.push_back(def.firstClockedCallNode() + cIdx);
      const auto lowClosure = wireClosure(def, lowNeeded);

      if (lowNeeded.size() < fullNeeded.size() ||
          (def.clocked && !def.clocked->fifos.empty())) {
        out << "    if (!gfsim::singleEdgeSamples && pyc_clock.isFullyKnown() "
               "&& !pyc_clock.value().toBool()) {\n";
        if (!lowNeeded.empty()) {
          // Temporarily suppress preparationBatches inside the low-clock block
          // so emitWires emits direct calls for the reduced lowNeeded closure.
          auto savedBatches = std::move(preparationBatches[module]);
          auto savedAdaptive = std::move(adaptiveBatches[module]);
          preparationBatches[module].clear();
          adaptiveBatches[module].clear();
          LogicalResult status = emitWires(out, def, lowNeeded, {}, false,
                                           nullptr, true, module);
          preparationBatches[module] = std::move(savedBatches);
          adaptiveBatches[module] = std::move(savedAdaptive);
          if (failed(status))
            return failure();
        }
        for (auto [cIdx, call] : llvm::enumerate(def.clockedCalls)) {
          if (lowClosure.test(def.firstClockedCallNode() + cIdx))
            continue;
          auto member = instanceName(call.receiver);
          if (failed(member))
            return failure();
          out << "      " << *member << ".pyc_prepare_low();\n";
        }
        if (def.clocked) {
          const auto &plan = *def.clocked;
          for (const auto &fifo : plan.fifos) {
            auto member = instanceName(fifo.instance);
            if (failed(member))
              return failure();
            out << "      " << *member << ".prepareLow();\n";
          }
          for (const auto &memory : plan.memories) {
            auto member = instanceName(memory.instance);
            if (failed(member))
              return failure();
            out << "      " << *member << ".prepareLow();\n";
          }
          if (needsDomain(plan))
            out << "      pyc_domain.prepareLow();\n";
        }
        for (auto [idx, output] : llvm::enumerate(def.outputs))
          if (preparesOutput(module, idx) && !wide.contains(output.port.port) &&
              !snapshotFields[module].contains(idx))
            out << "      " << preparedName(idx) << " = "
                << wireName(output.wire) << ";\n";
        auto operation = def.module;
        for (unsigned port = 0,
                      count = operation.getFunctionType().getNumResults();
             port < count; ++port) {
          auto whole = wide.find(port);
          if (whole != wide.end() && whole->second.snapshot)
            out << "      " << wholeSnapshotName(port) << " = "
                << whole->second.source << ";\n";
        }
        if (stablePreparations.contains(def.module))
          out << "      pyc_pending_low = false;\n";
        out << "      return;\n    }\n";
      }
    }
  }
  return success();
}

void BehavioralEmitter::emitQuiescenceExitCapture(raw_ostream &out,
                                                  unsigned module) {
  const auto &def = program.definitions[module];
  if (auto it = combQuiescentPlans.find(module);
      it != combQuiescentPlans.end()) {
    const auto &cplan = it->second;
    if (cplan.exactMemo && !def.preparationInputs.empty()) {
      out << "    pyc_comb_exact_valid_ = true;\n";
      for (unsigned w : def.preparationInputs)
        out << "    pyc_comb_exact_" << w << " = " << wireName(w) << ";\n";
    }
    if (cplan.hasIdleDontCare) {
      out << "    if (pyc_idle_guards_zero) {\n"
          << "      pyc_comb_idle_valid_ = true;\n";
      for (unsigned rel : cplan.relevantInputs)
        out << "      pyc_comb_rel_" << rel << " = " << wireName(rel) << ";\n";
      out << "    } else {\n"
          << "      pyc_comb_idle_valid_ = false;\n"
          << "    }\n";
    }
    return;
  }
  if (statefulQuiescent.test(module)) {
    const bool hasDom = def.clocked && needsDomain(*def.clocked);
    StringRef risingCond =
        hasDom ? "(pyc_sample.rising && !pyc_sample.resetActive && "
                 "pyc_sample.fault == gfsim::SampledClockFault::None)"
               : "pyc_q_active_rising";
    out << "    if (" << risingCond << ") {\n"
        << "      pyc_armed_quiescent_ = true;\n";
    for (unsigned w : def.preparationInputs)
      out << "      pyc_prev_in_" << w << " = " << wireName(w) << ";\n";
    out << "    } else {\n"
        << "      pyc_armed_quiescent_ = false;\n"
        << "    }\n";
  }
}
