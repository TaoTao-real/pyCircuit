"""Unit and 4-state RTL checks for the proved IssueQueue2Picker thermometer reduction."""

from __future__ import annotations

import ast
import shutil
import subprocess
from pathlib import Path

import pytest
from pycircuit.formal import verify_issue_queue_thermometer

pytestmark = pytest.mark.unit
ROOT = Path(__file__).resolve().parents[2]
EXAMPLE_PY = ROOT / "examples/issue_queue_2picker/issue_queue_2picker.py"

SV_FOUR_STATE_HARNESS = """\
module iq_model #(parameter bit USE_EDGE = 0) (
  input  logic       clk,
  input  logic       rst,
  input  logic       in_valid,
  input  logic [7:0] in_data,
  input  logic       out0_ready,
  input  logic       out1_ready,
  output logic       in_ready,
  output logic       out0_valid,
  output logic [7:0] out0_data,
  output logic       out1_valid,
  output logic [7:0] out1_data,
  output logic [3:0] dbg_valid,
  output logic [31:0] dbg_data
);
  logic s_v [0:3];
  logic [7:0] s_d [0:3];
  logic a1_v [0:3], a2_v [0:3], en [0:3];
  logic [7:0] a1_d [0:3], a2_d [0:3];
  logic pop0, pop1, push;
  logic pref1, pref2, pref3;

  always_comb begin
    pop0 = s_v[0] & out0_ready;
    pop1 = s_v[1] & out1_ready & pop0;
    in_ready = (~s_v[3]) | pop0;
    push = in_valid & in_ready;
    out0_valid = s_v[0];
    out0_data  = s_d[0];
    out1_valid = s_v[1];
    out1_data  = s_d[1];

    a1_v[0] = pop0 ? s_v[1] : s_v[0];
    a1_d[0] = pop0 ? s_d[1] : s_d[0];
    a1_v[1] = pop0 ? s_v[2] : s_v[1];
    a1_d[1] = pop0 ? s_d[2] : s_d[1];
    a1_v[2] = pop0 ? s_v[3] : s_v[2];
    a1_d[2] = pop0 ? s_d[3] : s_d[2];
    a1_v[3] = pop0 ? 1'b0   : s_v[3];
    a1_d[3] = pop0 ? s_d[3] : s_d[3];

    a2_v[0] = pop1 ? a1_v[1] : a1_v[0];
    a2_d[0] = pop1 ? a1_d[1] : a1_d[0];
    a2_v[1] = pop1 ? a1_v[2] : a1_v[1];
    a2_d[1] = pop1 ? a1_d[2] : a1_d[1];
    a2_v[2] = pop1 ? a1_v[3] : a1_v[2];
    a2_d[2] = pop1 ? a1_d[3] : a1_d[2];
    a2_v[3] = pop1 ? 1'b0    : a1_v[3];
    a2_d[3] = pop1 ? a1_d[3] : a1_d[3];

    if (USE_EDGE) begin
      en[0] = push & (~a2_v[0]);
      en[1] = push & a2_v[0] & (~a2_v[1]);
      en[2] = push & a2_v[1] & (~a2_v[2]);
      en[3] = push & a2_v[2] & (~a2_v[3]);
    end else begin
      en[0] = push & (~a2_v[0]);
      pref1 = push & a2_v[0];
      en[1] = pref1 & (~a2_v[1]);
      pref2 = pref1 & a2_v[1];
      en[2] = pref2 & (~a2_v[2]);
      pref3 = pref2 & a2_v[2];
      en[3] = pref3 & (~a2_v[3]);
    end

    dbg_valid = {s_v[3], s_v[2], s_v[1], s_v[0]};
    dbg_data  = {s_d[3], s_d[2], s_d[1], s_d[0]};
  end

  always_ff @(posedge clk) begin
    if (rst) begin
      for (int i = 0; i < 4; i++) begin
        s_v[i] <= 1'b0;
        s_d[i] <= 8'h00;
      end
    end else begin
      for (int i = 0; i < 4; i++) begin
        s_v[i] <= a2_v[i] | en[i];
        s_d[i] <= en[i] ? in_data : a2_d[i];
      end
    end
  end
endmodule

module tb;
  logic clk = 1'b0;
  logic rst = 1'b1;
  logic in_valid, out0_ready, out1_ready;
  logic [7:0] in_data;
  logic ir_a, o0v_a, o1v_a, ir_b, o0v_b, o1v_b;
  logic [7:0] o0d_a, o1d_a, o0d_b, o1d_b;
  logic [3:0] dv_a, dv_b;
  logic [31:0] dd_a, dd_b;

  iq_model #(.USE_EDGE(1'b0)) ref_dut (
    .clk(clk), .rst(rst), .in_valid(in_valid), .in_data(in_data),
    .out0_ready(out0_ready), .out1_ready(out1_ready),
    .in_ready(ir_a), .out0_valid(o0v_a), .out0_data(o0d_a),
    .out1_valid(o1v_a), .out1_data(o1d_a), .dbg_valid(dv_a), .dbg_data(dd_a)
  );
  iq_model #(.USE_EDGE(1'b1)) opt_dut (
    .clk(clk), .rst(rst), .in_valid(in_valid), .in_data(in_data),
    .out0_ready(out0_ready), .out1_ready(out1_ready),
    .in_ready(ir_b), .out0_valid(o0v_b), .out0_data(o0d_b),
    .out1_valid(o1v_b), .out1_data(o1d_b), .dbg_valid(dv_b), .dbg_data(dd_b)
  );

  function automatic logic bit4(input int sel);
    case (sel & 3)
      0: bit4 = 1'b0;
      1: bit4 = 1'b1;
      2: bit4 = 1'bx;
      default: bit4 = 1'bz;
    endcase
  endfunction

  task automatic step_and_check(
    input logic iv, input logic [7:0] id, input logic r0, input logic r1
  );
    in_valid = iv;
    in_data = id;
    out0_ready = r0;
    out1_ready = r1;
    #1;
    if (ir_a !== ir_b || o0v_a !== o0v_b || o0d_a !== o0d_b ||
        o1v_a !== o1v_b || o1d_a !== o1d_b || dv_a !== dv_b || dd_a !== dd_b) begin
      $display("MISMATCH pre-edge dv_a=%b dv_b=%b dd_a=%h dd_b=%h", dv_a, dv_b, dd_a, dd_b);
      $fatal(1);
    end
    clk = 1'b1;
    #1;
    clk = 1'b0;
    #1;
    if (dv_a !== dv_b || dd_a !== dd_b) begin
      $display("MISMATCH post-edge dv_a=%b dv_b=%b dd_a=%h dd_b=%h", dv_a, dv_b, dd_a, dd_b);
      $fatal(1);
    end
  endtask

  initial begin
    in_valid = 1'b0;
    in_data = 8'h00;
    out0_ready = 1'b0;
    out1_ready = 1'b0;
    #1 clk = 1'b1; #1 clk = 1'b0;
    rst = 1'b0;

    // Sweep all 4^3 = 64 four-state control combinations across occupancy transitions.
    for (int epoch = 0; epoch < 256; epoch++) begin
      logic [7:0] payload;
      if ((epoch % 7) == 3)
        payload = 8'b10xz_01xz;
      else
        payload = epoch[7:0] ^ 8'h5a;
      step_and_check(
        bit4(epoch),
        payload,
        bit4(epoch >> 2),
        bit4(epoch >> 4)
      );
      if ((epoch % 41) == 40) begin
        rst = 1'b1;
        #1 clk = 1'b1; #1 clk = 1'b0;
        rst = 1'b0;
      end
    end
    $display("PASS_4STATE_THERMOMETER");
    $finish;
  end
endmodule
"""


def test_example_uses_adjacent_thermometer_edge_insertion() -> None:
    tree = ast.parse(EXAMPLE_PY.read_text(encoding="utf-8"), filename=str(EXAMPLE_PY))
    assigned = {
        target.id
        for node in ast.walk(tree)
        if isinstance(node, ast.Assign)
        for target in node.targets
        if isinstance(target, ast.Name)
    }
    assert {"en0", "en1", "en2", "en3"} <= assigned
    assert not ({"pref1", "pref2", "pref3"} & assigned)


@pytest.mark.parametrize("depth", [4, 16])
def test_four_state_kleene_thermometer_smt_proof(depth: int) -> None:
    pytest.importorskip("z3")
    receipt, holey_witness = verify_issue_queue_thermometer(
        depth=depth, data_width=8, clause_id="IQ-THERM-001"
    )
    assert receipt.passed
    # Confirm holey witness actually violates contiguous prefix order v[0] >= ... >= v[N-1].
    bits = [holey_witness[f"s{idx}_valid"] for idx in range(depth)]
    assert any(bits[idx] < bits[idx + 1] for idx in range(depth - 1))


def test_four_state_iverilog_cross_check(tmp_path: Path) -> None:
    iverilog = shutil.which("iverilog")
    vvp = shutil.which("vvp")
    if iverilog is None or vvp is None:
        pytest.skip("iverilog/vvp not installed in this environment")
    sv_file = tmp_path / "tb_iq_4state.sv"
    sim_bin = tmp_path / "tb_iq_4state.vvp"
    sv_file.write_text(SV_FOUR_STATE_HARNESS, encoding="utf-8")
    subprocess.run(
        [iverilog, "-g2012", "-s", "tb", "-o", str(sim_bin), str(sv_file)],
        check=True,
        capture_output=True,
        text=True,
        timeout=30,
    )
    completed = subprocess.run(
        [vvp, str(sim_bin)],
        check=True,
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert "PASS_4STATE_THERMOMETER" in completed.stdout
