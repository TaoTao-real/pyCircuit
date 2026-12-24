#ifndef GFSIM_SIMSYSTEM_H
#define GFSIM_SIMSYSTEM_H

#include "gfsim/ObservationSlot.h"
#include "gfsim/SimModule.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <string_view>
#include <vector>

namespace gfsim {

enum class SimSystemState { PreBuild, Built, Ready, Failed };
enum class SimStepResult { InvalidState, Running, Quiescent, Failed };
enum class SimFailurePhase { None, Build, Evaluate, Check, Drive, Xfer };

struct SimWindowResult {
  std::size_t completedSamples;
  SimStepResult status;
  // Closed generated replay reports fully committed cycles served from a preview.
  std::size_t previewedCycles = 0;
};

struct SimFailureInfo {
  SimFailurePhase phase = SimFailurePhase::None;
  std::string_view code;
  std::string_view message;
  std::string_view instance;
  std::string_view sourceJson;
  std::string_view checkIdJson;
};

class SimSystem {
public:
  virtual ~SimSystem() = default;

  bool AttachObservations(ObservationSlots &observations) noexcept {
    if (state_ != SimSystemState::PreBuild || observations_)
      return false;
    observations_ = &observations;
    return true;
  }

  bool HasObservations(const ObservationSlots &observations) const noexcept {
    return observations_ == &observations;
  }

  // Register a top-level module. Its nested children are reached through the
  // parent's callbacks, not additional entries in this system list.
  bool AddModule(SimModule &module) {
    if (state_ != SimSystemState::PreBuild ||
        std::find(roots_.begin(), roots_.end(), &module) != roots_.end())
      return false;
    roots_.push_back(&module);
    return true;
  }

  bool OwnsOnly(const SimModule &module) const noexcept {
    return roots_.size() == 1 && roots_.front() == &module;
  }

  void Build() {
    if (state_ != SimSystemState::PreBuild)
      return;
    try {
      for (SimModule *module : roots_)
        module->Build();
      if (!FinalizeBuild()) {
        fail(SimFailurePhase::Build);
        return;
      }
      buildCompleted_ = true;
      state_ = SimSystemState::Built;
    } catch (...) {
      fail(SimFailurePhase::Build);
    }
  }

  SimStepResult Step() {
    macroBackoffSkip_ = 0;
    consecutiveUnitHorizons_ = 0;
    return stepPhaseInternal();
  }

  void SetMacroBackoffEnabled(bool enabled) noexcept {
    macroBackoffEnabled_ = enabled;
    macroBackoffSkip_ = 0;
    consecutiveUnitHorizons_ = 0;
  }

  // Advance up to maxCycles clock cycles under constant driven boundary inputs,
  // folding interior cycles via proof-authorized macro-stepping when available
  // and executing the boundary cycle through the standard Step() pipeline.
  SimWindowResult StepUpTo(std::uint64_t maxCycles) {
    if (state_ == SimSystemState::Failed)
      return {0, SimStepResult::Failed, 0};
    if (state_ != SimSystemState::Ready)
      return {0, SimStepResult::InvalidState, 0};
    if (maxCycles == 0)
      return {0, SimStepResult::Running, 0};

    bool hasWork = false;
    unsigned declaredPhases = 0;
    for (const SimModule *module : roots_) {
      hasWork |= module->HasWork();
      const unsigned mp = module->MacroClockPhases();
      if (mp != 0) {
        if (declaredPhases != 0 && declaredPhases != mp) {
          fail(SimFailurePhase::Evaluate);
          return {0, SimStepResult::InvalidState, 0};
        }
        declaredPhases = mp;
      }
    }
    if (!hasWork)
      return {0, SimStepResult::Quiescent, 0};

    const bool hasObservations =
        observations_ != nullptr && !observations_->Descriptors().empty();
    const std::uint64_t sysLimit =
        std::max<std::uint64_t>(1, MaxSystemMacroStep());
    const bool canFold = roots_.size() == 1 && !hasObservations &&
                         sysLimit > 1 && roots_.front()->CanXfer();

    std::uint64_t k = 1;
    if (canFold && maxCycles > 1) {
      if (macroBackoffEnabled_ && macroBackoffSkip_ > 0) {
        --macroBackoffSkip_;
      } else {
        SimModule *root = roots_.front();
        const std::uint64_t rawH = std::max<std::uint64_t>(1, root->MaxMacroStep());
        k = std::min({maxCycles, sysLimit, rawH});
        if (macroBackoffEnabled_) {
          if (rawH <= 1) {
            ++consecutiveUnitHorizons_;
            if (consecutiveUnitHorizons_ >= 4) {
              const unsigned shift =
                  consecutiveUnitHorizons_ >= 7 ? 3u : (consecutiveUnitHorizons_ - 4u);
              macroBackoffSkip_ = 1u << shift; // 1, 2, 4, max 8 cycles
            }
          } else {
            consecutiveUnitHorizons_ = 0;
            macroBackoffSkip_ = 0;
          }
        }
      }
    }

    std::uint64_t folded = k - 1;
    if (folded > 0) {
      SimModule *root = roots_.front();
      const unsigned foldPhases =
          declaredPhases != 0 ? declaredPhases
                              : std::max(1u, root->PrepareMacroClockPhase(0));
      if (folded >
          (std::numeric_limits<std::uint64_t>::max() - cycle_) / foldPhases) {
        fail(SimFailurePhase::Evaluate);
        return {0, SimStepResult::Failed, 0};
      }
      if (root->TryApplyMacroStep(folded)) {
        cycle_ += folded * foldPhases;
      } else {
        k = 1;
        folded = 0;
      }
    }

    // Execute one complete clock cycle across all roots (even when k == 1 due
    // to observations, multi-root composition, or system Precheck limits).
    unsigned phases = 0;
    for (SimModule *module : roots_) {
      const unsigned rp = std::max(1u, module->PrepareMacroClockPhase(0));
      if (phases != 0 && phases != rp) {
        fail(SimFailurePhase::Evaluate);
        return {static_cast<std::size_t>(folded), SimStepResult::InvalidState,
                static_cast<std::size_t>(folded)};
      }
      phases = rp;
    }
    if (phases == 0)
      phases = 1;

    const auto status0 = stepPhaseInternal();
    if (status0 != SimStepResult::Running)
      return {static_cast<std::size_t>(folded), status0,
              static_cast<std::size_t>(folded)};

    for (unsigned p = 1; p < phases; ++p) {
      for (SimModule *module : roots_)
        module->PrepareMacroClockPhase(p);
      const auto statusP = stepPhaseInternal();
      if (statusP != SimStepResult::Running)
        return {static_cast<std::size_t>(folded), statusP,
                static_cast<std::size_t>(folded)};
    }
    return {static_cast<std::size_t>(k), SimStepResult::Running,
            static_cast<std::size_t>(folded)};
  }

  std::uint64_t MaxMacroStep() const noexcept {
    if (state_ != SimSystemState::Ready || roots_.size() != 1 ||
        (observations_ != nullptr && !observations_->Descriptors().empty()))
      return 1;
    const std::uint64_t sysLimit =
        std::max<std::uint64_t>(1, MaxSystemMacroStep());
    if (sysLimit <= 1)
      return 1;
    SimModule *root = roots_.front();
    if (!root->HasWork() || !root->CanXfer())
      return 1;
    return std::min(sysLimit, std::max<std::uint64_t>(1, root->MaxMacroStep()));
  }

  // Both callbacks receive the zero-based sample index. Sample observes the
  // successful Step after the whole system has committed it.
  template <class Drive, class Sample>
  SimWindowResult Replay(std::size_t samples, Drive &&drive, Sample &&sample) {
    if (state_ == SimSystemState::Failed)
      return {0, SimStepResult::Failed};
    if (state_ != SimSystemState::Ready)
      return {0, SimStepResult::InvalidState};

    for (std::size_t index = 0; index < samples; ++index) {
      drive(index);
      const auto status = Step();
      if (status != SimStepResult::Running)
        return {index, status};
      sample(index);
    }
    return {samples, SimStepResult::Running};
  }

  void Reset() noexcept {
    if (state_ != SimSystemState::Built && state_ != SimSystemState::Ready &&
        !(state_ == SimSystemState::Failed && buildCompleted_))
      return;

    discardAll();
    for (SimModule *module : roots_)
      module->Reset();
    for (SimModule *module : roots_)
      module->Xfer();
    if (observations_)
      observations_->Reset();
    cycle_ = 0;
    macroBackoffSkip_ = 0;
    consecutiveUnitHorizons_ = 0;
    failureInfo_ = {};
    state_ = SimSystemState::Ready;
  }

  void ReportStat() {
    for (SimModule *module : roots_)
      module->ReportStat();
  }

  SimSystemState state() const noexcept { return state_; }
  std::uint64_t cycle() const noexcept { return cycle_; }
  SimFailureInfo failureInfo() const noexcept { return failureInfo_; }

protected:
  virtual bool FinalizeBuild() noexcept { return true; }
  virtual bool Precheck() noexcept = 0;
  // Systems default to single-cycle commit granularity so custom Precheck()
  // hooks cannot be bypassed across interior folded cycles unless a generated
  // check-free system explicitly authorizes multi-cycle windows.
  virtual std::uint64_t MaxSystemMacroStep() const noexcept { return 1; }
  virtual SimFailureInfo DescribeFailure(SimFailurePhase phase) const noexcept {
    switch (phase) {
    case SimFailurePhase::Build:
      return {phase, "runtime_failure", "model Build failed", {}, {}, {}};
    case SimFailurePhase::Evaluate:
      return {phase, "runtime_failure", "model evaluation failed", {}, {}, {}};
    case SimFailurePhase::Check:
      return {phase, "runtime_failure", "model check failed", {}, {}, {}};
    case SimFailurePhase::Drive:
      return {phase, "runtime_failure", "model drive failed", {}, {}, {}};
    case SimFailurePhase::Xfer:
      return {phase, "runtime_failure", "model transfer failed", {}, {}, {}};
    case SimFailurePhase::None:
      return {};
    }
    return {};
  }

private:
  SimStepResult stepPhaseInternal() {
    if (state_ == SimSystemState::Failed)
      return SimStepResult::Failed;
    if (state_ != SimSystemState::Ready)
      return SimStepResult::InvalidState;

    bool hasWork = false;
    for (const SimModule *module : roots_)
      hasWork |= module->HasWork();
    if (!hasWork)
      return SimStepResult::Quiescent;

    // Time belongs to the system and observation records, not module Work.
    if (cycle_ == std::numeric_limits<std::uint64_t>::max()) {
      fail(SimFailurePhase::Evaluate);
      return SimStepResult::Failed;
    }

    try {
      Work();
    } catch (...) {
      failureInfo_ = DescribeFailure(SimFailurePhase::Evaluate);
      state_ = SimSystemState::Failed;
    }

    return Xfer() ? SimStepResult::Running : SimStepResult::Failed;
  }

  void Work() {
    for (SimModule *module : roots_)
      module->Work();
  }

  bool Xfer() noexcept {
    if (state_ == SimSystemState::Failed) {
      discardAll();
      return false;
    }
    // Check the complete system before any root or nested child commits state.
    bool accepted = Precheck();
    for (const SimModule *module : roots_)
      accepted &= module->CanXfer();
    if (observations_)
      accepted &= observations_->Precommit(cycle_);
    if (!accepted) {
      discardAll();
      failureInfo_ = DescribeFailure(SimFailurePhase::Check);
      state_ = SimSystemState::Failed;
      return false;
    }
    for (SimModule *module : roots_)
      module->Xfer();
    ++cycle_;
    if (observations_)
      observations_->Xfer(cycle_);
    return true;
  }

  void discardAll() noexcept {
    for (SimModule *module : roots_)
      module->DiscardNext();
    if (observations_)
      observations_->DiscardNext();
  }

  void fail(SimFailurePhase phase) noexcept {
    discardAll();
    failureInfo_ = DescribeFailure(phase);
    state_ = SimSystemState::Failed;
  }

  std::vector<SimModule *> roots_;
  ObservationSlots *observations_ = nullptr;
  SimSystemState state_ = SimSystemState::PreBuild;
  std::uint64_t cycle_ = 0;
  bool buildCompleted_ = false;
  bool macroBackoffEnabled_ = true;
  unsigned macroBackoffSkip_ = 0;
  unsigned consecutiveUnitHorizons_ = 0;
  SimFailureInfo failureInfo_;
};

} // namespace gfsim

#endif // GFSIM_SIM_SYSTEM_H
