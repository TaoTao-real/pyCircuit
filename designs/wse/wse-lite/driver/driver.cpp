#include "statistics.hpp"
#include "swimlanes.hpp"
#ifdef PYC_WSE_MACROSTEP_ENABLED
#include "macrostep_bridge.hpp"
#endif
#include <array>
#include <bit>
#include <chrono>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <optional>
#include <source_location>

namespace {
using namespace fixture;
using gfsim::Bits;
using Command = align::CalendarCommand;

std::size_t env_workers() {
  const char *raw = std::getenv("PYC_WORKERS");
  const unsigned long parsed = raw ? std::strtoul(raw, nullptr, 10) : 1;
  return parsed > 0 ? static_cast<std::size_t>(parsed) : 1;
}

struct PhaseTimer {
  bool enabled = false;
  double setup_seconds = 0.0;
  double dut_sample_seconds = 0.0;
  double dut_commit_seconds = 0.0;
  double host_drive_seconds = 0.0;
  double host_check_seconds = 0.0;
};

template <unsigned W> auto known(unsigned value) {
  return gfsim::wire<Bits<W>>::known(Bits<W>{value});
}
template <class Wire>
auto value(const Wire &w,
           std::source_location where = std::source_location::current()) {
  check(w.isFullyKnown(),
        "unknown output at driver line " + std::to_string(where.line()));
  return w.value();
}
struct Simulation {
  std::size_t worker_count = env_workers();
  pyc_dut dut{worker_count};
  Inputs pins{};
  Mask cycles = 0;
  std::array<unsigned, 8> epochs{};
  PhaseTimer *timer = nullptr;
#ifdef PYC_GFSIM_SINGLE_EDGE
  bool pending_edge = false;
#endif
  Simulation() {
    dut.system().Build();
    dut.system().Reset();
    for (auto port : requests)
      pins.*port = decltype(pins.task0)::known({});
  }
  void reset() {
    epochs.fill(0);
    pins.pyc_7079635f727374 = known<1>(1);
    pins.command = decltype(pins.command)::known({});
    sample();
    commit();
    pins.pyc_7079635f727374 = known<1>(0);
  }
  void edge(bool high) {
    pins.pyc_7079635f636c6b = known<1>(high);
    dut.drive(pins);
    check(dut.system().Step() == gfsim::SimStepResult::Running,
          "simulation step failed");
  }
#ifdef PYC_GFSIM_SINGLE_EDGE
  Outputs sample() {
    if (!pending_edge) {
      if (timer && timer->enabled) {
        auto t0 = std::chrono::steady_clock::now();
        edge(true);
        timer->dut_sample_seconds +=
            std::chrono::duration<double>(std::chrono::steady_clock::now() - t0)
                .count();
      } else {
        edge(true);
      }
      pending_edge = true;
    }
    return dut.sample();
  }
  void commit() {
    if (!pending_edge) {
      if (timer && timer->enabled) {
        auto t0 = std::chrono::steady_clock::now();
        edge(true);
        timer->dut_commit_seconds +=
            std::chrono::duration<double>(std::chrono::steady_clock::now() - t0)
                .count();
      } else {
        edge(true);
      }
    }
    pending_edge = false;
    ++cycles;
  }
#else
  Outputs sample() {
    if (timer && timer->enabled) {
      auto t0 = std::chrono::steady_clock::now();
      edge(false);
      timer->dut_sample_seconds +=
          std::chrono::duration<double>(std::chrono::steady_clock::now() - t0)
              .count();
    } else {
      edge(false);
    }
    return dut.sample();
  }
  void commit() {
    if (timer && timer->enabled) {
      auto t0 = std::chrono::steady_clock::now();
      edge(true);
      timer->dut_commit_seconds +=
          std::chrono::duration<double>(std::chrono::steady_clock::now() - t0)
              .count();
    } else {
      edge(true);
    }
    ++cycles;
  }
#endif
  void issue(Command cmd) {
    pins.command = decltype(pins.command)::known(cmd);
    check(!value(sample().result_1).faults.value(), "command rejected");
    commit();
    pins.command = decltype(pins.command)::known({});
  }
  void install(unsigned opcode, const Image &image) {
    Command cmd{};
    cmd.opcode = Bits<3>{opcode};
    cmd.kind = Bits<2>{1};
    for (unsigned n = 0; n < nodes; ++n) {
      unsigned index = 0;
      for (auto [start, window] : image.windows[n]) {
        cmd.node = Bits<6>{n};
        cmd.index = Bits<6>{index++};
        cmd.window = {Bits<32>{start}, Bits<32>{window.duration},
                      Bits<6>{window.source}, Bits<5>{window.ports}};
        issue(cmd);
      }
    }
    cmd.kind = Bits<2>{2};
    cmd.schedule = {Bits<nodes>{image.members}, Bits<32>{image.arm},
                    Bits<32>{image.deadline}};
    issue(cmd);
  }
};

types::TaskRequest request(const Round &r, unsigned n) {
  auto &t = r.tasks[n];
  const auto &a = r.adds[n];
  return {
      Bits<1>{1},
      Bits<3>{r.opcode},
      Bits<3>{r.operation},
      Bits<3>{r.dtype},
      Bits<2 * nodes>{static_cast<Mask>(t.route),
                      static_cast<Mask>(t.route >> 64)},
      Bits<32>{t.src},
      Bits<32>{t.dst},
      Bits<32>{t.rows},
      Bits<32>{t.bytes},
      Bits<32>{t.src_stride},
      Bits<32>{t.dst_stride},
      Bits<32>{t.base},
      Bits<32>{t.capacity},
      Bits<32>{t.local},
      Bits<32>{r.expected[n]},
      {Bits<32>{a.lhs}, Bits<32>{a.rhs}, Bits<32>{a.dst}, Bits<32>{a.bytes}}};
}

void run_round(Simulation &sim, const Round &r, const Image &image,
               Swimlanes *lanes, bool fail = false,
               bool summary_check = false
#ifdef PYC_WSE_MACROSTEP_ENABLED
               ,
               wse_macrostep::Stats *mstats = nullptr,
               Simulation *exact_sim = nullptr
#endif
) {
  std::optional<Trace> trace;
  if (!summary_check)
    trace.emplace(r, image);
  std::array<Monitor, nodes> monitors{};
  Statistics stats;
  auto &epoch = sim.epochs[r.opcode];
  Command launch{};
  launch.kind = Bits<2>{3};
  launch.schedule.members = Bits<nodes>{r.compute_members};
  auto members = r.participants();
  Mask bound = image.deadline;
  for (auto &a : r.adds)
    bound = std::max(bound, (Mask{a.bytes} + payload - 1) / payload);
  launch.opcode = Bits<3>{r.opcode};
  unsigned next_epoch = epoch == 255 ? 1 : epoch + 1;
  if (lanes)
    lanes->begin(sim.cycles, r.opcode, next_epoch);
  sim.issue(launch);
#ifdef PYC_WSE_MACROSTEP_ENABLED
  if (exact_sim)
    exact_sim->issue(launch);
#endif
  Mask accepted = 0, done = 0;
  bool requests_cleared = false;
  unsigned tick = 0;
  Bits<links> previous{};
  PhaseTimer *timer = sim.timer;
  const bool timed = timer && timer->enabled;
  for (Mask cycle = 0; cycle < bound + 3 * nodes + 16; ++cycle) {
    std::chrono::steady_clock::time_point t_drive;
    if (timed)
      t_drive = std::chrono::steady_clock::now();
    if (accepted == members && !requests_cleared) {
      for (unsigned n = 0; n < nodes; ++n) {
        sim.pins.*requests[n] = decltype(sim.pins.task0)::known({});
#ifdef PYC_WSE_MACROSTEP_ENABLED
        if (exact_sim)
          exact_sim->pins.*requests[n] =
              decltype(exact_sim->pins.task0)::known({});
#endif
      }
      requests_cleared = true;
    }
#ifdef PYC_WSE_MACROSTEP_ENABLED
    if (mstats && mstats->enabled && summary_check && !fail) {
      auto jump = wse_macrostep::Bridge::try_fast_forward(
          sim.dut, cycle, members, accepted, *mstats);
      if (jump.dt > 0) {
        if (exact_sim) {
          for (Mask k = 0; k < jump.dt; ++k) {
            const Mask ex_cycle = cycle + k;
            if (accepted != members) {
              for (unsigned n = 0; n < nodes; ++n) {
                bool offer = (members & bit(n)) && !(accepted & bit(n)) &&
                             ex_cycle >= 3 * n;
                exact_sim->pins.*requests[n] =
                    decltype(exact_sim->pins.task0)::known(
                        offer ? request(r, n) : types::TaskRequest{});
              }
            }
            (void)exact_sim->sample();
            exact_sim->commit();
          }
        }
        if (jump.kind != wse_macrostep::Kind::M1_CheckInStutter)
          tick += static_cast<unsigned>(jump.dt);
        sim.cycles += jump.dt;
        cycle += jump.dt;
      }
    }
#endif
    if (accepted != members) {
      for (unsigned n = 0; n < nodes; ++n) {
        bool offer = (members & bit(n)) && !(accepted & bit(n)) && cycle >= 3 * n;
        const auto req_val = decltype(sim.pins.task0)::known(
            offer ? request(r, n) : types::TaskRequest{});
        sim.pins.*requests[n] = req_val;
#ifdef PYC_WSE_MACROSTEP_ENABLED
        if (exact_sim)
          exact_sim->pins.*requests[n] = req_val;
#endif
      }
    }
    if (timed)
      timer->host_drive_seconds +=
          std::chrono::duration<double>(std::chrono::steady_clock::now() - t_drive)
              .count();
    auto out = sim.sample();
#ifdef PYC_WSE_MACROSTEP_ENABLED
    if (exact_sim) {
      auto out_ex = exact_sim->sample();
      auto same_wire = [](const auto &lhs, const auto &rhs) {
        return lhs.isFullyKnown() && rhs.isFullyKnown() &&
               lhs.packed().value() == rhs.packed().value();
      };
      check(sim.cycles == exact_sim->cycles,
            "macrostep lockstep cycle count mismatch");
      check(same_wire(out.result_0, out_ex.result_0),
            "macrostep lockstep DomainStatus mismatch at cycle=" +
                std::to_string(sim.cycles));
      check(same_wire(out.result_1, out_ex.result_1),
            "macrostep lockstep NetworkStatus mismatch at cycle=" +
                std::to_string(sim.cycles));
      for (unsigned n = 0; n < nodes; ++n) {
        if (!same_wire(out.*statuses[n], out_ex.*statuses[n])) {
          auto a = value(out.*statuses[n]);
          auto b = value(out_ex.*statuses[n]);
          std::cerr << "LOCKSTEP_DIFF node=" << n << " sim_cycles=" << sim.cycles
                    << " round_cycle=" << cycle
                    << " phase=" << a.phase.value() << "/" << b.phase.value()
                    << " ready=" << a.ready.value() << "/" << b.ready.value()
                    << " done=" << a.done.value() << "/" << b.done.value()
                    << " epoch=" << a.epoch.value() << "/" << b.epoch.value()
                    << " tx_sent=" << a.tx_sent.value() << "/" << b.tx_sent.value()
                    << " rx_bytes=" << a.rx_bytes.value() << "/" << b.rx_bytes.value()
                    << " lhs=" << a.compute.lhs.valid.value() << "@" << a.compute.lhs.addr.value()
                    << "/" << b.compute.lhs.valid.value() << "@" << b.compute.lhs.addr.value()
                    << " iss=" << a.compute.issue.valid.value() << "@" << a.compute.issue.addr.value()
                    << "/" << b.compute.issue.valid.value() << "@" << b.compute.issue.addr.value()
                    << " wr=" << a.compute.write_req.valid.value() << "@" << a.compute.write_req.addr.value()
                    << "/" << b.compute.write_req.valid.value() << "@" << b.compute.write_req.addr.value()
                    << " wd=" << a.compute.write_done.valid.value() << "@" << a.compute.write_done.addr.value()
                    << "/" << b.compute.write_done.valid.value() << "@" << b.compute.write_done.addr.value()
                    << " rd_req=" << a.read_req.valid.value() << "@" << a.read_req.addr.value()
                    << "/" << b.read_req.valid.value() << "@" << b.read_req.addr.value()
                    << " rd_done=" << a.read_done.valid.value() << "@" << a.read_done.addr.value()
                    << "/" << b.read_done.valid.value() << "@" << b.read_done.addr.value()
                    << " m1=" << mstats->m1_jumps << "(" << mstats->m1_skipped_cycles << ")"
                    << " m2=" << mstats->m2_jumps << "(" << mstats->m2_skipped_cycles << ")"
                    << " m3=" << mstats->m3_jumps << "(" << mstats->m3_skipped_cycles << ")\n";
        }
        check(same_wire(out.*statuses[n], out_ex.*statuses[n]),
              "macrostep lockstep NodeStatus mismatch node=" +
                  std::to_string(n) +
                  " cycle=" + std::to_string(sim.cycles));
      }
      if (mstats)
        ++mstats->lockstep_comparisons;
    }
#endif
    std::chrono::steady_clock::time_point t_chk;
    if (timed)
      t_chk = std::chrono::steady_clock::now();
    auto domain = value(out.result_0);
    auto net = value(out.result_1);
    if (net.faults.value()) {
      unsigned first = std::countr_zero(net.faults.value());
      auto code = value(out.*statuses[first]).problem.value();
      const char *reasons[] = {"reservation conflict",
                               "invalid descriptor",
                               "stream",
                               "wrong epoch",
                               "range",
                               "segment gap",
                               "excess bytes",
                               "overflow"};
      check(fail && net.faults.value() == bit(1) && code == 0,
            std::string(domain.tick.value() >= image.deadline ? "timeout"
                                                              : reasons[code]) +
                " node=" + std::to_string(first) +
                " tick=" + std::to_string(domain.tick.value()));
      for (unsigned hold = 0; hold < 6; ++hold) {
        check(net.sent == Bits<links>{} && !net.injected.value() &&
                  !net.delivered.value(),
              "traffic after fault");
        sim.commit();
        auto frozen = sim.sample();
        net = value(frozen.result_1);
      }
      auto receiver = value(sim.sample().*statuses[1]);
      check(receiver.fault.value() && !receiver.done.value() &&
                net.faults.value() == bit(1),
            "fault not retained");
      std::cout << "PASS receive fault (+1 cycle) and freeze\n";
      return;
    }
    if (summary_check) {
      if (accepted != members) {
        for (unsigned n = 0; n < nodes; ++n) {
          if ((members & bit(n)) && !(accepted & bit(n))) {
            auto s = value(out.*statuses[n]);
            if (s.ready.value() && value(sim.pins.*requests[n]).valid.value())
              accepted |= bit(n);
          }
        }
      }
      if (domain.pyc_72656c65617365.value())
        ++tick;
      if (domain.retire.value()) {
        for (unsigned n = 0; n < nodes; ++n) {
          if (!(members & bit(n)))
            continue;
          auto s = value(out.*statuses[n]);
          check(s.done.value() && s.rx_posted.value() &&
                    s.epoch.value() == next_epoch &&
                    s.rx_bytes.value() == r.expected[n],
                "summary retirement check failed");
          done |= bit(n);
        }
        check(!fail && tick && done == members && net.empty.value(),
              "premature retirement");
        if (timed)
          timer->host_check_seconds +=
              std::chrono::duration<double>(std::chrono::steady_clock::now() - t_chk)
                  .count();
        epoch = next_epoch;
        sim.commit();
#ifdef PYC_WSE_MACROSTEP_ENABLED
        if (exact_sim) {
          exact_sim->epochs[r.opcode] = next_epoch;
          exact_sim->commit();
        }
#endif
        std::cout << "opcode," << r.opcode << ",epoch," << epoch
                  << ",task_cycles," << (cycle + 1) << ",summary_check,1\n";
        return;
      }
      if (timed)
        timer->host_check_seconds +=
            std::chrono::duration<double>(std::chrono::steady_clock::now() - t_chk)
                .count();
      sim.commit();
#ifdef PYC_WSE_MACROSTEP_ENABLED
      if (exact_sim)
        exact_sim->commit();
#endif
      continue;
    }
    auto active = domain.pyc_72656c65617365.value();
    if (active)
      check(accepted == members && domain.seen.value() == members &&
                domain.tick.value() == tick,
            "misaligned launch or tick");
    auto event = active ? trace->at(r, tick++) : Event{};
    check(net.injected.value() == event.injected && net.sent == event.sent &&
              net.readable == previous &&
              net.delivered.value() == event.delivered,
          "traffic mismatch tick=" + std::to_string(domain.tick.value()) +
              " injected=" + std::to_string(net.injected.value()) +
              " expected=" + std::to_string(event.injected));
    previous = net.sent;
    stats.network(domain, net, image);
    if (lanes)
      lanes->network(sim.cycles, domain, net);
    for (unsigned n = 0; n < nodes; ++n) {
      auto s = value(out.*statuses[n]);
      bool accept =
          s.ready.value() && value(sim.pins.*requests[n]).valid.value();
      if (accept)
        accepted |= bit(n);
      if (!tick && (members & bit(n)))
        check(s.epoch.value() == epoch && !s.rx_posted.value(),
              "premature epoch or RX");
      bool inject = net.injected.value() & bit(n);
      bool sink = r.operation && !r.tasks[n].rows;
      if (lanes)
        lanes->node(sim.cycles, n, s, accept, inject,
                    net.delivered.value() & bit(n), sink);
      stats.node(s, monitors[n], r.tasks[n], inject, sink);
      check_compute(s, r.adds[n], active ? domain.tick.value() : 0);
      monitors[n].observe(s, r.tasks[n], inject, event.landing[n], sink);
      if (s.done.value()) {
        check(s.rx_posted.value() && s.epoch.value() == next_epoch &&
                  s.rx_bytes.value() == r.expected[n],
              "premature completion");
        done |= bit(n);
      }
    }
    if (domain.retire.value()) {
      check(!fail && tick && done == members && net.empty.value(),
            "premature retirement");
      if (lanes)
        lanes->retire(sim.cycles, image);
      if (timed)
        timer->host_check_seconds +=
            std::chrono::duration<double>(std::chrono::steady_clock::now() - t_chk)
                .count();
      epoch = next_epoch;
      sim.commit();
      stats.report(r.opcode, epoch, cycle + 1);
      return;
    }
    if (timed)
      timer->host_check_seconds +=
          std::chrono::duration<double>(std::chrono::steady_clock::now() - t_chk)
              .count();
    sim.commit();
  }
  throw std::runtime_error("round timeout");
}

void check_failure() {
  Round bad{1, 0, 0, 3};
  bad.tasks[0] = {0xe, 0, 0, 1, 4, 4, 4};
  Image image{3, arm, arm + 16};
  image.windows[0][arm + 1] = {0, 1, 1};
  image.windows[1][arm + 2] = {0, 16, 1};
  bad.tasks[1].base = 1;
  bad.tasks[1].capacity = 4;
  bad.expected[1] = 4;
  Simulation sim;
  sim.reset();
  sim.install(1, image);
  run_round(sim, bad, image, nullptr, true);
}
} // namespace

int main(int argc, char **argv) {
  try {
    if (argc == 2 && std::string(argv[1]) == "--check-fault") {
      check_failure();
      return 0;
    }
    std::filesystem::path tasks, calendar;
    const char *output = nullptr;
    const char *profile_out = nullptr;
    bool summary_check = false;
#ifdef PYC_WSE_MACROSTEP_ENABLED
    std::filesystem::path macrostep_cert;
    std::string macrostep_sha256;
    bool verify_lockstep = false;
#endif
    for (int i = 1; i < argc;) {
      std::string_view option = argv[i];
      if (option == "--summary-check") {
        summary_check = true;
        ++i;
#ifdef PYC_WSE_MACROSTEP_ENABLED
      } else if (i + 1 < argc && option == "--macrostep" &&
                 macrostep_cert.empty()) {
        macrostep_cert = argv[i + 1];
        summary_check = true;
        i += 2;
      } else if (i + 1 < argc && option == "--macrostep-sha256" &&
                 macrostep_sha256.empty()) {
        macrostep_sha256 = argv[i + 1];
        i += 2;
      } else if (option == "--verify-macrostep-lockstep") {
        verify_lockstep = true;
        ++i;
#endif
      } else if (i + 1 < argc && option == "--case" && tasks.empty()) {
        tasks = std::filesystem::path(argv[i + 1]) / "workload.tsv";
        i += 2;
      } else if (i + 1 < argc && option == "--tasks" && tasks.empty()) {
        tasks = argv[i + 1];
        i += 2;
      } else if (i + 1 < argc && option == "--calreg" && calendar.empty()) {
        calendar = argv[i + 1];
        i += 2;
      } else if (i + 1 < argc && option == "--trace" && !output) {
        output = argv[i + 1];
        i += 2;
      } else if (i + 1 < argc && option == "--profile-json" && !profile_out) {
        profile_out = argv[i + 1];
        i += 2;
      } else {
        throw std::runtime_error(
            "usage: wse-task [--case dir | --tasks file] [--calreg file] "
            "[--trace file.json] [--summary-check] [--profile-json file.json] "
            "| --check-fault");
      }
    }
    check(!(summary_check && output),
          "--summary-check cannot be combined with --trace");
    if (tasks.empty())
      tasks = "workloads/ffn_allgather/workload.tsv";
    if (calendar.empty())
      calendar = tasks.parent_path() / "calreg.tsv";
    auto rounds = read_tasks(tasks.c_str());
    auto loads = read_calreg(calendar.c_str());
    validate_inputs(rounds, loads);
    std::optional<Swimlanes> lanes;
    if (output) {
      check(!std::filesystem::exists(output) ||
                (!std::filesystem::equivalent(tasks, output) &&
                 !std::filesystem::equivalent(calendar, output)),
            "trace would overwrite input");
      lanes.emplace(output);
    }
    PhaseTimer timer;
    timer.enabled = (profile_out != nullptr);
#ifdef PYC_WSE_MACROSTEP_ENABLED
    wse_macrostep::Stats mstats;
    if (!macrostep_cert.empty()) {
      wse_macrostep::verify_certificate_or_throw(macrostep_cert,
                                                 macrostep_sha256);
      mstats.enabled = true;
      mstats.lockstep_verified = verify_lockstep;
    } else if (verify_lockstep) {
      throw std::runtime_error(
          "--verify-macrostep-lockstep requires --macrostep <cert.json>");
    }
    std::unique_ptr<Simulation> exact_sim;
    if (verify_lockstep)
      exact_sim = std::make_unique<Simulation>();
#endif
    auto start = std::chrono::steady_clock::now();
    Simulation sim;
    sim.timer = &timer;
    Mask setup_cycles = 0;
    unsigned load = 0;
    const Image local{};
    if (loads.empty()) {
      auto t0 = std::chrono::steady_clock::now();
      sim.reset();
#ifdef PYC_WSE_MACROSTEP_ENABLED
      if (exact_sim)
        exact_sim->reset();
#endif
      if (timer.enabled)
        timer.setup_seconds +=
            std::chrono::duration<double>(std::chrono::steady_clock::now() - t0)
                .count();
      setup_cycles = sim.cycles;
    }
    for (unsigned i = 0; i < rounds.size(); ++i) {
      if (load < loads.size() && i + 1 == loads[load].first_round) {
        // The domain locks CalReg until reset. Reload only after retirement.
        auto before = sim.cycles;
        auto t0 = std::chrono::steady_clock::now();
        sim.reset();
        for (const auto &[opcode, image] : loads[load].images)
          sim.install(opcode, image);
#ifdef PYC_WSE_MACROSTEP_ENABLED
        if (exact_sim) {
          exact_sim->reset();
          for (const auto &[opcode, image] : loads[load].images)
            exact_sim->install(opcode, image);
        }
#endif
        if (timer.enabled)
          timer.setup_seconds +=
              std::chrono::duration<double>(std::chrono::steady_clock::now() - t0)
                  .count();
        setup_cycles += sim.cycles - before;
        ++load;
      }
      auto &round = rounds[i];
      const Image &image =
          round.members ? loads[load - 1].images.at(round.opcode) : local;
      run_round(sim, round, image, lanes ? &*lanes : nullptr, false,
                summary_check
#ifdef PYC_WSE_MACROSTEP_ENABLED
                ,
                &mstats, exact_sim.get()
#endif
      );
    }
    if (lanes)
      lanes->finish();
    double seconds =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - start)
            .count();
    if (profile_out) {
      constexpr bool is_two_state =
#ifdef PYC_GFSIM_TWO_STATE
          true;
#else
          false;
#endif
      constexpr bool is_single_edge =
#ifdef PYC_GFSIM_SINGLE_EDGE
          true;
#else
          false;
#endif
      std::ofstream pf(profile_out);
      check(bool(pf), "cannot write profile json");
      pf << std::setprecision(9) << "{\n"
         << "  \"wall_seconds\": " << seconds << ",\n"
         << "  \"cycles\": " << sim.cycles << ",\n"
         << "  \"setup_cycles\": " << setup_cycles << ",\n"
         << "  \"task_cycles\": " << (sim.cycles - setup_cycles) << ",\n"
         << "  \"cycles_per_second\": " << (sim.cycles / seconds) << ",\n"
         << "  \"workers\": " << sim.worker_count << ",\n"
         << "  \"two_state\": " << (is_two_state ? "true" : "false") << ",\n"
         << "  \"single_edge\": " << (is_single_edge ? "true" : "false") << ",\n"
         << "  \"summary_check\": " << (summary_check ? "true" : "false") << ",\n"
         << "  \"setup_install_wall_seconds\": " << timer.setup_seconds << ",\n"
         << "  \"dut_sample_seconds\": " << timer.dut_sample_seconds << ",\n"
         << "  \"dut_commit_seconds\": " << timer.dut_commit_seconds << ",\n"
         << "  \"host_drive_seconds\": " << timer.host_drive_seconds << ",\n"
         << "  \"host_check_stats_seconds\": " << timer.host_check_seconds
#ifdef PYC_WSE_MACROSTEP_ENABLED
         << ",\n  \"macrostep_enabled\": " << (mstats.enabled ? "true" : "false")
         << ",\n  \"macrostep_lockstep_verified\": "
         << (mstats.lockstep_verified ? "true" : "false")
         << ",\n  \"macrostep_lockstep_comparisons\": "
         << mstats.lockstep_comparisons
         << ",\n  \"macrostep_m1_jumps\": " << mstats.m1_jumps
         << ",\n  \"macrostep_m1_skipped_cycles\": " << mstats.m1_skipped_cycles
         << ",\n  \"macrostep_m2_jumps\": " << mstats.m2_jumps
         << ",\n  \"macrostep_m2_skipped_cycles\": " << mstats.m2_skipped_cycles
         << ",\n  \"macrostep_m3_jumps\": " << mstats.m3_jumps
         << ",\n  \"macrostep_m3_skipped_cycles\": " << mstats.m3_skipped_cycles
         << ",\n  \"macrostep_total_skipped_cycles\": "
         << mstats.total_skipped_cycles()
         << ",\n  \"explicit_gfsim_cycles\": "
         << (sim.cycles - mstats.total_skipped_cycles())
#endif
         << "\n}\n";
    }
    std::cout << "benchmark,wall_seconds," << seconds << ",cycles,"
              << sim.cycles << ",setup_cycles," << setup_cycles
              << ",cycles_per_second," << sim.cycles / seconds << '\n';
    std::cout << "PASS " << rows << "x" << cols << " Calendar, "
              << rounds.size() << " rounds, CalReg loads=" << loads.size()
              << '\n';
  } catch (const std::exception &e) {
    std::cerr << "FAIL " << e.what() << '\n';
    return 1;
  }
}
