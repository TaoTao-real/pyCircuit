// One successful, reset-inactive transaction on known Bits. The initial
// equations are independent of q so that the same output supports induction.
#include "pycircuit/Dialect/ACIR/ACIRDialect.h"
#include "pycircuit/Dialect/GFIR/GFIRDialect.h"
#include "pycircuit/Dialect/GFIR/StructuredProgram.h"
#include "mlir/IR/Verifier.h"
#include "mlir/Parser/Parser.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"
#include <algorithm>
#include <map>

using namespace mlir;
namespace ac = acir::ac;
namespace gf = acir::gfir;
namespace json = llvm::json;

namespace {
// An optional sidecar describing the very same SSA bindings as the SMT step.
// Reads alias their live term. The access log preserves the order of Rule
// reads and writes, including snapshots superseded by later writes.
// Also records indexed state-group templates and multi-cycle uninterpreted
// payload-only inputs for downstream QF_UFBV table/sort abstraction.
struct StepGraph {
  json::Object nodes, init, next, outputs, stateGroups;
  json::Array order, accesses, payloadOnlyInputs;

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
      obj["nodes"] = std::move(nodes);
      obj["init"] = std::move(init);
      obj["next"] = std::move(next);
      obj["outputs"] = std::move(outputs);
      obj["order"] = std::move(order);
      obj["accesses"] = std::move(accesses);
      obj["state_groups"] = std::move(stateGroups);
      obj["payload_only_inputs"] = std::move(payloadOnlyInputs);
      os << json::Value(std::move(obj)) << '\n';
      return llvm::Error::success();
    });
  }
};

struct SelectEdge {
  std::string result, onTrue, onFalse;
};

class StepEmitter {
  ac::HardwareAnalysis hardware;
  llvm::raw_ostream &out;
  StepGraph *graph;
  DenseMap<Value, std::string> terms;
  SmallVector<std::string> inputNames, stateNames, committed, candidate;
  SmallVector<SelectEdge> selectEdges;
  llvm::StringSet<> interpretedTerms;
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

  void populateMetadata() {
    if (!graph)
      return;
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

    // Fixed-point backward propagation of bit-interpreted terms across
    // value-preserving select data arms and multi-cycle state updates.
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
    SmallVector<std::string> payloadInputs;
    for (const std::string &inName : inputNames) {
      if (!interpretedTerms.contains("i_" + inName))
        payloadInputs.push_back(inName);
    }
    llvm::sort(payloadInputs);
    for (const std::string &inName : payloadInputs)
      graph->payloadOnlyInputs.emplace_back(inName);
  }

  void declare(StringRef name, uint64_t width) {
    out << "(declare-fun " << name << " () (_ BitVec " << width << "))\n";
  }

  void equation(StringRef name, StringRef value) {
    out << "(assert (= " << name << " " << value << "))\n";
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
    std::string expr;
    StringRef opcode;
    json::Object attrs;
    bool marksAllArgsInterpreted = true;
    if (auto constant = dyn_cast<ac::BitsConstant4Op>(op)) {
      StringRef pattern = constant.getPattern();
      if (pattern.find_first_not_of("01") != StringRef::npos)
        return op.emitOpError("SMT does not abstract X/Z constants");
      expr = "#b" + pattern.str();
      opcode = "const";
      if (graph)
        attrs["bits"] = pattern.str();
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
      if (graph)
        attrs["bits"] = padded;
    } else if (auto unary = dyn_cast<ac::BitsUnaryOp>(op)) {
      if (unary.getOpcode() != "not")
        return op.emitOpError("unsupported SMT unary operation");
      expr = "(bvnot " + args[0] + ")";
      opcode = unary.getOpcode();
    } else if (auto binary = dyn_cast<ac::BitsBinaryOp>(op)) {
      StringRef code = binary.getOpcode();
      if (code != "and" && code != "or" && code != "xor" && code != "add" &&
          code != "sub" && code != "mul" && code != "shl" && code != "lshr" &&
          code != "ashr")
        return op.emitOpError("unsupported SMT binary operation");
      expr = "(bv" + code.str() + " " + args[0] + " " + args[1] + ")";
      opcode = code;
    } else if (auto cmp = dyn_cast<ac::BitsCompareOp>(op)) {
      StringRef pred = cmp.getPredicate();
      std::string code;
      if (pred == "eq" || pred == "ne")
        code = pred == "eq" ? "=" : "distinct";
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
      if (graph)
        attrs["low"] = *low;
    } else if (auto resize = dyn_cast<ac::BitsResizeOp>(op)) {
      opcode = "resize";
      if (graph)
        attrs["mode"] = resize.getMode().str();
      auto from = hardware.getPackedWidth(resize.getInput().getType(), {}, &op);
      if (failed(from))
        return failure();
      if (resize.getMode() == "trunc") {
        expr =
            "((_ extract " + std::to_string(*width - 1) + " 0) " + args[0] + ")";
      } else {
        std::string mode =
            resize.getMode() == "sext" ? "sign_extend" : "zero_extend";
        expr = "((_ " + mode + " " + std::to_string(*width - *from) + ") " +
               args[0] + ")";
      }
    } else {
      return op.emitOpError("unsupported SMT expression");
    }
    std::string name = "v" + std::to_string(serial++);
    out << "(define-fun " << name << " () (_ BitVec " << *width << ") " << expr
        << ")\n";
    terms[result] = name;
    if (marksAllArgsInterpreted) {
      for (const std::string &arg : args)
        interpretedTerms.insert(arg);
    } else {
      interpretedTerms.insert(args[0]);
      selectEdges.push_back({name, args[1], args[2]});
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
    auto &body = op.getBody().front();
    for (auto [arg, input] :
         llvm::zip_equal(body.getArguments(), op.getCaptures())) {
      auto found = terms.find(input);
      if (found == terms.end())
        return op.emitOpError("unavailable SMT capture");
      terms[arg] = std::string(found->second);
    }
    // Writes replace the candidate, while a previously read SSA value retains
    // its old term. Only later reads within this Rule observe the replacement.
    for (Operation &step : body.without_terminator()) {
      if (isa<gf::ReadOp, gf::WriteOp>(step)) {
        auto access = plan.stateAccesses.find(&step);
        if (access == plan.stateAccesses.end())
          return step.emitOpError("expected local SMT state");
        auto &slot = candidate[access->second];
        if (auto write = dyn_cast<gf::WriteOp>(step)) {
          auto found = terms.find(write.getValue());
          if (found == terms.end() || write.getIndex() ||
              plan.writePaths.contains(&step))
            return step.emitOpError("expected a whole scalar SMT write");
          slot = found->second;
        } else {
          terms[step.getResult(0)] = slot;
        }
        if (graph)
          graph->accesses.emplace_back(
              json::Object{{"op", isa<gf::WriteOp>(step) ? "write" : "read"},
                           {"name", committed[access->second].substr(2)},
                           {"term", slot}});
      } else if (failed(compute(step))) {
        return failure();
      }
    }
    auto values = cast<gf::YieldOp>(body.getTerminator()).getValues();
    for (auto use : rule.resultUses) {
      auto found = terms.find(values[use.getOrdinal()]);
      if (found == terms.end())
        return use.emitOpError("missing SMT result");
      terms[use.getValue()] = std::string(found->second);
    }
    return success();
  }

public:
  StepEmitter(ModuleOp package, llvm::raw_ostream &out, StepGraph *graph)
      : hardware(package), out(out), graph(graph) {}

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
    if (!plan.methods.empty() || !plan.fifos.empty() ||
        !plan.memories.empty() || plan.rules.front().sampled)
      return module.emitOpError(
          "SMT does not handle resources, Methods or sampling");

    out << "; Two-state GFIR: one successful step, no reset or discard\n"
           "(set-logic QF_BV)\n";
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
      declare(terms[input], *width);
      if (graph)
        graph->node(terms[input], "input", *width);
    }
    for (auto var : plan.variables) {
      auto literal = var.getInitial().getDefiningOp<ac::BitsConstant4Op>();
      if (!simple(var.getSymName()) || !literal || var.getResetValue() ||
          var->hasAttr("ac.payload_constraint") ||
          literal.getPattern().find_first_not_of("01") != StringRef::npos)
        return var.emitOpError(
            "SMT requires a simple scalar variable with a known constant4 initializer");
      std::string name = var.getSymName().str();
      stateNames.push_back(name);
      committed.push_back("q_" + name);
      for (StringRef prefix : {"q_", "n_", "init_"})
        declare(prefix.str() + name, literal.getPattern().size());
      equation("init_" + name, "#b" + literal.getPattern().str());
      if (graph) {
        graph->node(committed.back(), "state", literal.getPattern().size());
        graph->init[name] = literal.getPattern().str();
      }
    }
    candidate = committed;
    // Iterate the verified dependency schedule, never module text order.
    // Direct Rule results (including early snapshots) are bound on Rule exit.
    for (unsigned node : d.order) {
      if (node == d.wires.size()) {
        if (failed(transaction(plan)))
          return failure();
        continue;
      }
      const auto &wire = d.wires[node];
      Value v = wire.endpoint.value;
      if (!wire.endpoint.path.empty() || !isa<ac::BitsType>(v.getType()))
        return module.emitOpError("SMT requires scalar Bits wires");
      if (isa<BlockArgument>(v) || wire.ruleResult)
        continue;
      if (wire.state)
        terms[v] = committed[*wire.state];
      else if (failed(compute(*v.getDefiningOp())))
        return failure();
    }
    for (auto [index, value] : llvm::enumerate(candidate)) {
      equation("n_" + committed[index].substr(2), value);
      if (graph)
        graph->next[committed[index].substr(2)] = value;
    }
    for (const auto &result : d.outputs) {
      StringRef name =
          cast<StringAttr>(module.getOutputNames()[result.port.port]).getValue();
      const auto &wire = d.wires[result.wire];
      auto found = terms.find(wire.endpoint.value);
      if (found == terms.end() || !simple(name))
        return module.emitOpError("unsupported SMT output");
      declare("o_" + name.str(), wire.width);
      equation("o_" + name.str(), found->second);
      if (graph)
        graph->outputs[name.str()] = found->second;
    }
    populateMetadata();
    return success();
  }
};
} // namespace

int main(int argc, char **argv) {
  bool exportGraph = argc == 4 && StringRef(argv[2]) == "--graph";
  if (argc != 2 && !exportGraph) {
    llvm::errs() << "usage: pycircuit-gfir-smt GFIR.mlir [--graph graph.json]\n";
    return 2;
  }
  if (exportGraph && (StringRef(argv[3]) == "-" ||
                      llvm::sys::fs::equivalent(argv[1], argv[3]))) {
    llvm::errs() << "graph must go to a separate file\n";
    return 2;
  }
  DialectRegistry dialects;
  dialects.insert<ac::ACIRDialect, gf::GFIRDialect>();
  MLIRContext context(dialects);
  context.loadAllAvailableDialects();
  auto package = parseSourceFile<ModuleOp>(argv[1], &context);
  if (!package || failed(mlir::verify(*package)))
    return 1;
  auto program = gf::analyzeStructured(*package);
  if (failed(program))
    return 1;
  std::string text;
  llvm::raw_string_ostream out(text);
  StepGraph graph;
  if (failed(StepEmitter(*package, out, exportGraph ? &graph : nullptr)
                 .emit(*program)))
    return 1;
  if (exportGraph) {
    if (auto err = graph.write(argv[3])) {
      llvm::logAllUnhandledErrors(std::move(err), llvm::errs(), "graph: ");
      return 1;
    }
  }
  llvm::outs() << text;
  return 0;
}
