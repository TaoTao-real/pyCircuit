#ifndef GFSIM_SIMMODULE_H
#define GFSIM_SIMMODULE_H

#include "gfsim/SimObj.h"

#include <cstdint>

namespace gfsim {

// Concrete empty module. A generated definition adds typed ports, Work rule
// methods and owned child instances. Storage leaf definitions override the
// same lifecycle and own their state. Parents explicitly visit their children;
// the base adds no connection registry, scheduler or implicit storage.
class SimModule : public SimObj {
public:
  using SimObj::SimObj;

  void Build() override {}
  void Work() override {}
  void Xfer() noexcept override {}
  void DiscardNext() noexcept override {}
  void Reset() noexcept override {}
  void ReportStat() override {}
  bool HasWork() const noexcept override { return false; }

  // Proof-authorized multi-cycle macro-step hooks. A generated root module
  // overrides these only when compile-time formal verification proves 1-step
  // equivalence under constant boundary inputs.
  virtual std::uint64_t MaxMacroStep() const noexcept { return 1; }
  virtual void ApplyMacroStep(std::uint64_t /*cycles*/) noexcept {}
  virtual bool TryApplyMacroStep(std::uint64_t cycles) noexcept {
    ApplyMacroStep(cycles);
    return true;
  }
  virtual unsigned MacroClockPhases() const noexcept { return 0; }
  virtual unsigned PrepareMacroClockPhase(unsigned /*phase*/) noexcept {
    return 1;
  }
};

} // namespace gfsim

#endif // GFSIM_SIMMODULE_H
