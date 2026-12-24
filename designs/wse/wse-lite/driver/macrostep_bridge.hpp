#pragma once
// Proof-Authorized Macro-Step Fast-Forward Bridge for WSE-Lite (Stage 3).
// Fail-Closed: refuses activation unless a valid Z3 formal proof certificate
// (wse-lite-stage2-stage3-proof-certificate-v1) matching the hardware model
// bundle SHA-256 authorizes M1, M2, M3, and S2.

#include "pycircuit_system.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>

namespace wse_macrostep {

enum class Kind : std::uint8_t {
  None = 0,
  M1_CheckInStutter = 1,
  M2_QuiescentWait = 2,
  M3_StreamingComputeShift = 3,
};

struct Stats {
  bool enabled = false;
  bool lockstep_verified = false;
  std::uint64_t lockstep_comparisons = 0;
  std::uint64_t m1_jumps = 0;
  std::uint64_t m1_skipped_cycles = 0;
  std::uint64_t m2_jumps = 0;
  std::uint64_t m2_skipped_cycles = 0;
  std::uint64_t m3_jumps = 0;
  std::uint64_t m3_skipped_cycles = 0;

  std::uint64_t total_skipped_cycles() const noexcept {
    return m1_skipped_cycles + m2_skipped_cycles + m3_skipped_cycles;
  }
};

struct StepDecision {
  Kind kind = Kind::None;
  std::uint64_t dt = 0;
};

inline void verify_certificate_or_throw(
    const std::filesystem::path &cert_path,
    std::string_view expected_sha256 = "") {
  std::ifstream in(cert_path);
  if (!in)
    throw std::runtime_error("macrostep certificate missing: " +
                             cert_path.string());
  std::ostringstream buf;
  buf << in.rdbuf();
  const std::string text = buf.str();

  auto require_substr = [&](std::string_view needle, const char *reason) {
    if (text.find(needle) == std::string::npos)
      throw std::runtime_error(std::string("macrostep certificate rejected: ") +
                               reason);
  };

  require_substr("\"wse-lite-stage2-stage3-proof-certificate-v1\"",
                 "schema mismatch");
  if (text.find("\"certificate_valid\": true") == std::string::npos &&
      text.find("\"certificate_valid\":true") == std::string::npos) {
    throw std::runtime_error(
        "macrostep certificate rejected: certificate_valid is not true");
  }
  require_substr("\"M1_phase0_staggered_checkin_stutter_skip\"",
                 "missing M1 theorem authorization");
  require_substr("\"M2_phase1_phase2_quiescent_affine_tick_jump\"",
                 "missing M2 theorem authorization");
  require_substr("\"M3_steady_state_compute_52B_pipeline_shift\"",
                 "missing M3 theorem authorization");
  require_substr("\"S2_sparse_table_proposal_and_resident_epoch_reuse\"",
                 "missing S2 theorem authorization");

  if (!expected_sha256.empty()) {
    const std::string sha_token =
        "\"model_bundle_sha256\": \"" + std::string(expected_sha256) + "\"";
    const std::string sha_token_compact =
        "\"model_bundle_sha256\":\"" + std::string(expected_sha256) + "\"";
    if (text.find(sha_token) == std::string::npos &&
        text.find(sha_token_compact) == std::string::npos) {
      throw std::runtime_error(
          "macrostep certificate rejected: model_bundle_sha256 mismatch");
    }
  }
}

struct Bridge {
  static constexpr unsigned kNodes = 40;
  static constexpr std::uint32_t kPayloadBytes = 52;

  template <class T>
  static void set_committed(pyc_behavior::State<T> &st,
                            const gfsim::wire<T> &val) noexcept {
    st.reset(val);
    st.commit();
    st.hold();
  }

  static std::array<pyc_gfir_module_12 *, kNodes>
  tiles(pyc_gfir_module_13 &body) noexcept {
    return {
        &body.pyc_child_Tile,
        &body.pyc_child_pyc_54696c655f5f31,
        &body.pyc_child_pyc_54696c655f5f32,
        &body.pyc_child_pyc_54696c655f5f33,
        &body.pyc_child_pyc_54696c655f5f34,
        &body.pyc_child_pyc_54696c655f5f35,
        &body.pyc_child_pyc_54696c655f5f36,
        &body.pyc_child_pyc_54696c655f5f37,
        &body.pyc_child_pyc_54696c655f5f38,
        &body.pyc_child_pyc_54696c655f5f39,
        &body.pyc_child_pyc_54696c655f5f3130,
        &body.pyc_child_pyc_54696c655f5f3131,
        &body.pyc_child_pyc_54696c655f5f3132,
        &body.pyc_child_pyc_54696c655f5f3133,
        &body.pyc_child_pyc_54696c655f5f3134,
        &body.pyc_child_pyc_54696c655f5f3135,
        &body.pyc_child_pyc_54696c655f5f3136,
        &body.pyc_child_pyc_54696c655f5f3137,
        &body.pyc_child_pyc_54696c655f5f3138,
        &body.pyc_child_pyc_54696c655f5f3139,
        &body.pyc_child_pyc_54696c655f5f3230,
        &body.pyc_child_pyc_54696c655f5f3231,
        &body.pyc_child_pyc_54696c655f5f3232,
        &body.pyc_child_pyc_54696c655f5f3233,
        &body.pyc_child_pyc_54696c655f5f3234,
        &body.pyc_child_pyc_54696c655f5f3235,
        &body.pyc_child_pyc_54696c655f5f3236,
        &body.pyc_child_pyc_54696c655f5f3237,
        &body.pyc_child_pyc_54696c655f5f3238,
        &body.pyc_child_pyc_54696c655f5f3239,
        &body.pyc_child_pyc_54696c655f5f3330,
        &body.pyc_child_pyc_54696c655f5f3331,
        &body.pyc_child_pyc_54696c655f5f3332,
        &body.pyc_child_pyc_54696c655f5f3333,
        &body.pyc_child_pyc_54696c655f5f3334,
        &body.pyc_child_pyc_54696c655f5f3335,
        &body.pyc_child_pyc_54696c655f5f3336,
        &body.pyc_child_pyc_54696c655f5f3337,
        &body.pyc_child_pyc_54696c655f5f3338,
        &body.pyc_child_pyc_54696c655f5f3339,
    };
  }

  static bool access_raw_matches(const pyc_gfir_module_3 &port,
                                 unsigned expected_valid,
                                 std::uint32_t expected_addr,
                                 std::uint32_t expected_size) noexcept {
    const auto &w = port.pyc_state_0.value();
    if (!w.isFullyKnown())
      return false;
    const auto a = w.value();
    return a.valid.value() == expected_valid &&
           a.addr.value() == expected_addr &&
           a.size.value() == expected_size;
  }

  static bool access_state_raw_matches(
      const pyc_behavior::State<::types::Access> &st, unsigned expected_valid,
      std::uint32_t expected_addr, std::uint32_t expected_size) noexcept {
    const auto &w = st.value();
    if (!w.isFullyKnown())
      return false;
    const auto a = w.value();
    return a.valid.value() == expected_valid &&
           a.addr.value() == expected_addr &&
           a.size.value() == expected_size;
  }

  static bool access_matches(const pyc_gfir_module_3 &port,
                             std::uint32_t expected_addr,
                             std::uint32_t expected_size) noexcept {
    return access_raw_matches(port, 1, expected_addr, expected_size);
  }

  static bool access_state_matches(
      const pyc_behavior::State<::types::Access> &st,
      std::uint32_t expected_addr, std::uint32_t expected_size) noexcept {
    return access_state_raw_matches(st, 1, expected_addr, expected_size);
  }

  static bool reduce_settled_idle(const pyc_gfir_module_6 &red,
                                  std::uint32_t expected_addr,
                                  std::uint32_t expected_size) noexcept {
    return access_state_raw_matches(red.pyc_state_0, 0, expected_addr,
                                    expected_size) &&
           access_state_raw_matches(red.pyc_state_1, 0, expected_addr,
                                    expected_size) &&
           access_state_raw_matches(red.pyc_state_2, 0, expected_addr,
                                    expected_size) &&
           access_state_raw_matches(red.pyc_state_3, 0, expected_addr,
                                    expected_size);
  }

  static bool compute_settled_idle(const pyc_gfir_module_10 &cc,
                                   const ::types::AddTask &add) noexcept {
    const auto &rem = cc.pyc_state_0.value();
    if (!rem.isFullyKnown() || rem.value().value() != 0)
      return false;
    const std::uint32_t len = static_cast<std::uint32_t>(add.length.value());
    const std::uint32_t idle_lhs =
        static_cast<std::uint32_t>(add.lhs.value()) + len;
    const std::uint32_t idle_rhs =
        static_cast<std::uint32_t>(add.rhs.value()) + len;
    const std::uint32_t idle_dst =
        static_cast<std::uint32_t>(add.dst.value()) + len;
    return access_raw_matches(cc.pyc_child_a, 0, idle_lhs, 0) &&
           access_raw_matches(cc.pyc_child_b, 0, idle_rhs, 0) &&
           reduce_settled_idle(cc.pyc_child_ReduceUnit, idle_dst, 0) &&
           access_raw_matches(cc.pyc_child_done, 0, idle_dst, 0);
  }

  static bool node_mem_and_reduce_settled_idle(
      const pyc_gfir_module_11 &nd, const ::types::TaskRequest &task) noexcept {
    const auto &tx = nd.pyc_child_Transmit;
    const auto &rx = nd.pyc_child_Receive;
    if (pyc_behavior::isOne(rx.pyc_child_fifo.valid()))
      return false;
    if (!tx.pyc_state_1.value().isFullyKnown() ||
        !tx.pyc_state_3.value().isFullyKnown() ||
        !rx.pyc_state_2.value().isFullyKnown())
      return false;
    const auto rx_pkt_w = rx.pyc_child_fifo.data();
    if (!rx_pkt_w.isFullyKnown())
      return false;
    const auto rx_pkt = rx_pkt_w.value();

    const std::uint32_t tx_src_row =
        static_cast<std::uint32_t>(tx.pyc_state_1.value().value().value());
    const std::uint32_t tx_offset =
        static_cast<std::uint32_t>(tx.pyc_state_3.value().value().value());
    const std::uint32_t tx_rem =
        static_cast<std::uint32_t>(task.row_bytes.value()) - tx_offset;
    const std::uint32_t tx_sz =
        tx_rem > kPayloadBytes ? kPayloadBytes : (tx_rem & 0x3fU);
    const std::uint32_t tx_addr = tx_src_row + tx_offset;

    const bool is_red = task.red_op.value() != 0;
    const bool sink = is_red && task.row_count.value() == 0;
    const std::uint32_t rx_off =
        static_cast<std::uint32_t>(rx_pkt.dst_addr.value()) -
        static_cast<std::uint32_t>(task.rx_base.value());
    const std::uint32_t rx_addr =
        is_red ? (static_cast<std::uint32_t>(task.local_addr.value()) + rx_off)
               : static_cast<std::uint32_t>(rx_pkt.dst_addr.value());
    const std::uint32_t rx_sz =
        static_cast<std::uint32_t>(rx_pkt.effective_bytes.value());
    const std::uint32_t rx_pending_dst =
        static_cast<std::uint32_t>(rx.pyc_state_2.value().value().value());

    const std::uint32_t exp_rd_addr = sink ? rx_addr : tx_addr;
    const std::uint32_t exp_rd_sz = sink ? rx_sz : tx_sz;
    if (!access_raw_matches(nd.pyc_child_VirtualMemory.pyc_child_read_done, 0,
                            exp_rd_addr, exp_rd_sz))
      return false;
    if (!reduce_settled_idle(nd.pyc_child_ReduceUnit, rx_pending_dst,
                             exp_rd_sz))
      return false;
    const std::uint32_t exp_wr_addr = sink ? rx_pending_dst : rx_addr;
    const std::uint32_t exp_wr_sz = sink ? exp_rd_sz : rx_sz;
    return access_raw_matches(nd.pyc_child_VirtualMemory.pyc_child_write_done,
                              0, exp_wr_addr, exp_wr_sz);
  }

  static void shift_access(pyc_behavior::State<::types::Access> &st,
                           std::uint32_t byte_shift) noexcept {
    auto cur = st.value().value();
    cur.addr = gfsim::Bits<32>{cur.addr.value() + byte_shift};
    set_committed(st, gfsim::wire<::types::Access>::known(cur));
  }

  static StepDecision try_fast_forward(pyc_dut &dut, std::uint64_t cycle,
                                       std::uint64_t members,
                                       std::uint64_t accepted,
                                       Stats &stats) noexcept {
    auto &body = dut.root_->pyc_body;
    auto &align = body.pyc_child_AlignDomain;

    // Require fully known quiescent network & fault-free domain.
    if (!body.pyc_child_network_empty.pyc_state_0.value().isFullyKnown() ||
        body.pyc_child_network_empty.pyc_state_0.value().value().value() != 0)
      return {};
    if (!body.pyc_child_ResolveReservations.pyc_state_0.value().isFullyKnown() ||
        body.pyc_child_ResolveReservations.pyc_state_0.value().value().value() != 0)
      return {};
    if (!align.pyc_state_0.value().isFullyKnown() ||
        !align.pyc_state_1.value().isFullyKnown() ||
        !align.pyc_state_2.value().isFullyKnown() ||
        !align.pyc_state_3.value().isFullyKnown() ||
        !align.pyc_state_4.value().isFullyKnown() ||
        !align.pyc_state_7.value().isFullyKnown())
      return {};

    const unsigned d_phase =
        static_cast<unsigned>(align.pyc_state_0.value().value().value());
    const std::uint64_t d_seen = align.pyc_state_1.value().value().value();
    const std::uint32_t d_tick =
        static_cast<std::uint32_t>(align.pyc_state_2.value().value().value());
    const std::uint64_t d_failure = align.pyc_state_3.value().value().value();
    const unsigned d_opcode =
        static_cast<unsigned>(align.pyc_state_4.value().value().value());
    const std::uint64_t d_comp_members =
        align.pyc_state_7.value().value().value();

    if (d_failure != 0 || d_opcode == 0)
      return {};

    const auto &sched_wire = align.pyc_state_6.value().element(d_opcode);
    if (!sched_wire.isFullyKnown())
      return {};
    const auto sched = sched_wire.value();
    const std::uint64_t eff_members = sched.members.value() | d_comp_members;
    if (eff_members != members)
      return {};

    const auto tile_ptrs = tiles(body);

    // Theorem M1: Phase-0 staggered check-in stutter skip.
    if (d_phase == 0) {
      if (accepted == members || d_seen != accepted)
        return {};
      const std::uint64_t pending = members & ~accepted;
      if (pending == 0)
        return {};
      const unsigned next_node =
          static_cast<unsigned>(std::countr_zero(pending));
      const std::uint64_t next_offer_cycle = 3ULL * next_node;
      if (cycle >= next_offer_cycle)
        return {};

      for (unsigned i = 0; i < kNodes; ++i) {
        auto &nd = tile_ptrs[i]->pyc_child_Node;
        if (!nd.pyc_state_1.value().isFullyKnown() ||
            !nd.pyc_state_0.value().isFullyKnown())
          return {};
        const unsigned np =
            static_cast<unsigned>(nd.pyc_state_1.value().value().value());
        const auto task = nd.pyc_state_0.value().value();
        const bool is_acc = (accepted & (1ULL << i)) != 0;
        // Settled check-in state: accepted nodes are in phase 2 (acknowledged),
        // unaccepted nodes are in phase 0 (idle), and all local pipelines settled.
        if (np != (is_acc ? 2U : 0U))
          return {};
        if (!node_mem_and_reduce_settled_idle(nd, task) ||
            !compute_settled_idle(nd.pyc_child_ComputeCore, task.add) ||
            pyc_behavior::isOne(nd.pyc_child_Transmit.pyc_child_fifo.valid()))
          return {};
      }

      const std::uint64_t dt = next_offer_cycle - cycle;
      if (dt == 0)
        return {};
      ++stats.m1_jumps;
      stats.m1_skipped_cycles += dt;
      return {Kind::M1_CheckInStutter, dt};
    }

    // Theorems M2 & M3 apply during active domain phases 1 and 2.
    if (d_phase != 1 && d_phase != 2)
      return {};
    if (d_tick >= (1U << 30))
      return {};

    // Check whether all communication members have already reached comm_done (phase == 6)
    std::uint64_t comm_done_mask = 0;
    for (unsigned i = 0; i < kNodes; ++i) {
      auto &nd = tile_ptrs[i]->pyc_child_Node;
      if (!nd.pyc_state_1.value().isFullyKnown())
        return {};
      if (nd.pyc_state_1.value().value().value() == 6)
        comm_done_mask |= (1ULL << i);
    }
    const bool all_comm_done =
        (comm_done_mask & sched.members.value()) == sched.members.value();

    std::uint64_t max_dt = 0;
    if (d_phase == 1) {
      if (d_opcode == 7)
        return {};
      const std::uint32_t arm =
          static_cast<std::uint32_t>(sched.arm.value());
      if (arm <= d_tick + 1)
        return {};
      max_dt = static_cast<std::uint64_t>(arm - 1 - d_tick);
    } else {
      // d_phase == 2: align.py expired requires ((comm_done & active.members) != active.members or not network_empty)
      if (d_opcode == 7 || all_comm_done) {
        max_dt = (1ULL << 30) - d_tick;
      } else {
        const std::uint32_t deadline =
            static_cast<std::uint32_t>(sched.deadline.value());
        if (deadline <= d_tick + 1)
          return {};
        max_dt = static_cast<std::uint64_t>(deadline - 1 - d_tick);
      }
    }

    if (max_dt == 0)
      return {};

    bool any_m3_compute = false;
    std::uint64_t complete_mask = 0;
    std::array<bool, kNodes> active_m3{};

    for (unsigned i = 0; i < kNodes; ++i) {
      auto &tile = *tile_ptrs[i];
      auto &nd = tile.pyc_child_Node;
      auto &cal = tile.pyc_child_CalReg;
      auto &tx = nd.pyc_child_Transmit;
      auto &rx = nd.pyc_child_Receive;
      auto &cc = nd.pyc_child_ComputeCore;

      if (!nd.pyc_state_1.value().isFullyKnown() ||
          !nd.pyc_state_0.value().isFullyKnown())
        return {};
      const unsigned np =
          static_cast<unsigned>(nd.pyc_state_1.value().value().value());
      const auto task = nd.pyc_state_0.value().value();

      // VirtualMemory 1-cycle ports, Node ReduceUnit, and RX FIFO must be settled idle.
      if (!node_mem_and_reduce_settled_idle(nd, task))
        return {};

      // Check CalReg inactivity bound in Phase 2 (opcode != 7).
      if (d_phase == 2 && d_opcode != 7) {
        if (!cal.pyc_state_1.value().isFullyKnown())
          return {};
        const unsigned cursor =
            static_cast<unsigned>(cal.pyc_state_1.value().value().value());
        const unsigned idx9 = (d_opcode << 6) | cursor;
        const auto &win_w = cal.pyc_state_0.value().element(idx9);
        if (!win_w.isFullyKnown())
          return {};
        const std::uint32_t w_start =
            static_cast<std::uint32_t>(win_w.value().start.value());
        if (w_start != 0) {
          if (d_tick >= w_start)
            return {};
          max_dt = std::min<std::uint64_t>(max_dt, w_start - d_tick);
        }
      }

      // Check Node FSM & TX/RX settlement.
      if (np == 0) {
        if ((eff_members & (1ULL << i)) != 0)
          return {};
      } else if (np == 4) {
        // Settled in TX: prefetch neither issues new reads nor drains to phase 5.
        if (!tx.pyc_state_0.value().isFullyKnown() ||
            !tx.pyc_state_4.value().isFullyKnown() ||
            !tx.pyc_state_5.value().isFullyKnown())
          return {};
        const std::uint32_t rows_left =
            static_cast<std::uint32_t>(tx.pyc_state_0.value().value().value());
        const std::uint32_t issued =
            static_cast<std::uint32_t>(tx.pyc_state_4.value().value().value());
        const std::uint32_t sent =
            static_cast<std::uint32_t>(tx.pyc_state_5.value().value().value());
        const std::uint32_t outstanding = issued - sent;
        const bool settled_tx =
            (rows_left == 0 && outstanding != 0) ||
            (rows_left != 0 && outstanding == 4);
        if (!settled_tx)
          return {};
      } else if (np == 5) {
        // Settled in RX wait: committed < expected_bytes.
        if (!rx.pyc_state_5.value().isFullyKnown())
          return {};
        const std::uint32_t committed =
            static_cast<std::uint32_t>(rx.pyc_state_5.value().value().value());
        if (committed == task.expected_bytes.value())
          return {};
      } else if (np == 6) {
        // Comm done: check below whether ComputeCore is idle or in M3 steady state.
      } else {
        // Transient phases 1, 2, 3, or fault 7: never skip.
        return {};
      }

      // Check ComputeCore: must be EITHER completely settled idle OR in Theorem M3
      // 6-stage 52B/cycle steady state!
      if (compute_settled_idle(cc, task.add)) {
        if (np == 6)
          complete_mask |= (1ULL << i);
      } else {
        if (!cc.pyc_state_0.value().isFullyKnown())
          return {};
        const std::uint32_t rem =
            static_cast<std::uint32_t>(cc.pyc_state_0.value().value().value());
        const std::uint32_t len =
            static_cast<std::uint32_t>(task.add.length.value());
        const std::uint32_t lhs =
            static_cast<std::uint32_t>(task.add.lhs.value());
        const std::uint32_t rhs =
            static_cast<std::uint32_t>(task.add.rhs.value());
        const std::uint32_t dst =
            static_cast<std::uint32_t>(task.add.dst.value());
        if (rem <= 2 * kPayloadBytes || len < rem)
          return {};
        const std::uint32_t off = len - rem;
        if (off < 6 * kPayloadBytes)
          return {};

        // Verify all 7 pipeline registers match Theorem M3 steady-state invariant!
        auto &red = cc.pyc_child_ReduceUnit;
        if (!access_matches(cc.pyc_child_a, lhs + off - 52, kPayloadBytes) ||
            !access_matches(cc.pyc_child_b, rhs + off - 52, kPayloadBytes) ||
            !access_state_matches(red.pyc_state_0, dst + off - 104, kPayloadBytes) ||
            !access_state_matches(red.pyc_state_1, dst + off - 156, kPayloadBytes) ||
            !access_state_matches(red.pyc_state_2, dst + off - 208, kPayloadBytes) ||
            !access_state_matches(red.pyc_state_3, dst + off - 260, kPayloadBytes) ||
            !access_matches(cc.pyc_child_done, dst + off - 312, kPayloadBytes))
          return {};

        const std::uint64_t core_dt = (rem - (kPayloadBytes + 1)) / kPayloadBytes;
        max_dt = std::min<std::uint64_t>(max_dt, core_dt);
        active_m3[i] = true;
        any_m3_compute = true;
      }
    }

    // In Phase 2, if all members are already done (and network empty), this
    // cycle retires to Phase 3 — do not skip retirement!
    if (d_phase == 2 && complete_mask == eff_members)
      return {};
    if (max_dt == 0)
      return {};

    // Apply closed-form state transformation for dt = max_dt cycles!
    const std::uint32_t dt32 = static_cast<std::uint32_t>(max_dt);
    set_committed(align.pyc_state_2,
                  gfsim::wire<gfsim::Bits<32>>::known(
                      gfsim::Bits<32>{d_tick + dt32}));

    if (any_m3_compute) {
      const std::uint32_t byte_shift = dt32 * kPayloadBytes;
      for (unsigned i = 0; i < kNodes; ++i) {
        if (!active_m3[i])
          continue;
        auto &cc = tile_ptrs[i]->pyc_child_Node.pyc_child_ComputeCore;
        const std::uint32_t rem =
            static_cast<std::uint32_t>(cc.pyc_state_0.value().value().value());
        set_committed(cc.pyc_state_0,
                      gfsim::wire<gfsim::Bits<32>>::known(
                          gfsim::Bits<32>{rem - byte_shift}));
        shift_access(cc.pyc_child_a.pyc_state_0, byte_shift);
        shift_access(cc.pyc_child_b.pyc_state_0, byte_shift);
        shift_access(cc.pyc_child_ReduceUnit.pyc_state_0, byte_shift);
        shift_access(cc.pyc_child_ReduceUnit.pyc_state_1, byte_shift);
        shift_access(cc.pyc_child_ReduceUnit.pyc_state_2, byte_shift);
        shift_access(cc.pyc_child_ReduceUnit.pyc_state_3, byte_shift);
        shift_access(cc.pyc_child_done.pyc_state_0, byte_shift);
      }
      ++stats.m3_jumps;
      stats.m3_skipped_cycles += max_dt;
      return {Kind::M3_StreamingComputeShift, max_dt};
    }

    ++stats.m2_jumps;
    stats.m2_skipped_cycles += max_dt;
    return {Kind::M2_QuiescentWait, max_dt};
  }
};

} // namespace wse_macrostep
