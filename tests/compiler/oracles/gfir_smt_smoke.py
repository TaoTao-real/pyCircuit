"""Check one native GFIR transaction. Put pycircuit-gfir-smt and z3 on PATH."""

from __future__ import annotations

import json
import subprocess
import tempfile
from pathlib import Path

MODULE = """
!b1 = !ac.bits<1>
!b8 = !ac.bits<8>
module attributes {gfir.contract = 1 : i64} {
  gfir.module @Step(%x: !b8, %sel: !b1, %payload: !b8) -> (!b8, !b8, !b8)
    attributes {source_owner = {package = "", path = "step.py"},
                input_names = ["x", "sel", "payload"],
                output_names = ["old", "snapshot", "held_payload"],
                domains = ["default"]} {
    %init = "ac.bits.constant4"() {pattern = "00000011"} : () -> !b8
    %z8 = "ac.bits.constant4"() {pattern = "00000000"} : () -> !b8
    gfir.var @r init %init : !b8
    gfir.var @slot0_data init %z8 : !b8
    gfir.var @slot1_data init %z8 : !b8
    gfir.rule @advance(%a = %x : !b8, %c = %sel : !b1, %p = %payload : !b8) -> (!b8) {
      %prior = gfir.read @r : !b8
      gfir.write @r, %a : !b8
      %mid = gfir.read @r : !b8
      %sum = "ac.bits.binary"(%prior, %mid) {opcode = "add"} : (!b8, !b8) -> !b8
      gfir.write @r, %sum : !b8
      %s0 = gfir.read @slot0_data : !b8
      %next0 = "ac.bits.select"(%c, %p, %s0) : (!b1, !b8, !b8) -> !b8
      gfir.write @slot0_data, %next0 : !b8
      gfir.write @slot1_data, %s0 : !b8
      gfir.yield %mid : !b8
    }
    %out = gfir.result @advance[0] : !b8
    %old = gfir.read @r : !b8
    %held = gfir.read @slot1_data : !b8
    gfir.yield %old, %out, %held : !b8, !b8, !b8
  }
  gfir.root @Step kind "module" {domains = [{name = "default", edge = "rising",
    clock = {generated = "pyc_clk"}, reset = {generated = "pyc_rst"}}]}
}
"""

# Check a noninitial state is feasible before checking for any violation.
CHECK = """
(push 1)
(assert (distinct q_r #x03))
(check-sat)
(pop 1)
(assert (or (distinct init_r #x03)
            (distinct o_old q_r)
            (distinct o_snapshot i_x)
            (distinct o_held_payload q_slot1_data)
            (distinct n_r (bvadd q_r i_x))
            (distinct n_slot0_data (ite (= i_sel #b1) i_payload q_slot0_data))
            (distinct n_slot1_data q_slot0_data)))
(check-sat)
"""


def main() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "step.mlir"
        source.write_text(MODULE, encoding="utf-8")
        command = ["pycircuit-gfir-smt", str(source)]
        step = subprocess.check_output(command, text=True)
        graph = Path(tmp) / "graph.json"
        emit = [*command, "--graph", str(graph)]
        if subprocess.check_output(emit, text=True) != step:
            raise RuntimeError("graph export changed the step")
        data = json.loads(graph.read_text(encoding="utf-8"))
        result = data["next"]["r"]
        if (
            data["init"]["r"] != "00000011"
            or data["outputs"]
            != {
                "old": "q_r",
                "snapshot": "i_x",
                "held_payload": "q_slot1_data",
            }
            or data["nodes"][result]
            != {
                "op": "add",
                "width": 8,
                "args": ["q_r", "i_x"],
                "statically_known": True,
            }
            or data["state_groups"] != {"slot*_data": ["slot0_data", "slot1_data"]}
            or data["payload_only_inputs"] != ["payload"]
            or data["bit_slice_symmetric_inputs"] != ["payload"]
            or len(data["subgraph_digest"]) != 64
        ):
            raise RuntimeError("graph lost snapshot, state groups, or payload metadata")
        answer = subprocess.check_output(
            ["z3", "-in", "-smt2"], input=step + CHECK, text=True
        )
        if answer.split() != ["sat", "unsat"]:
            raise RuntimeError(answer)
        source.write_text(MODULE.replace("00000011", "00000x11"), encoding="utf-8")
        rejected = subprocess.run(emit, text=True, capture_output=True, check=False)
        if (
            rejected.returncode != 1
            or rejected.stdout
            or json.loads(graph.read_text(encoding="utf-8")) != data
        ):
            raise RuntimeError(
                "X initializer must fail without emitting a partial step"
            )
        # Four-state mode admits X/Z constant4 patterns with exact v/k/z planes,
        # including partial-X/Z shift preservation matching gfsim::FourState.
        fs_mod = MODULE.replace("00000011", "0000xz11").replace(
            'opcode = "add"', 'opcode = "shl"'
        )
        source.write_text(fs_mod, encoding="utf-8")
        fs_step = subprocess.check_output([*emit, "--four-state"], text=True)
        fs_data = json.loads(graph.read_text(encoding="utf-8"))
        if (
            not fs_data["four_state"]
            or "(declare-fun q_r_k () (_ BitVec 8))" not in fs_step
            or "(bvshl " not in fs_step
        ):
            raise RuntimeError("four-state export missed v/k/z planes or shift")
        fs_check = (
            "(assert (= q_r_v #b00000011))\n"
            "(assert (= q_r_k #b11110011))\n"
            "(assert (= q_r_z #b00000100))\n"
            "(assert (= i_x_v #b00000001))\n"
            "(assert (= i_x_k #b11111111))\n"
            "(assert (= i_x_z #b00000000))\n"
            "(assert (or (distinct n_r_v #b00000110)"
            " (distinct n_r_k #b11100111)"
            " (distinct n_r_z #b00001000)))\n"
            "(check-sat)\n"
        )
        fs_ans = subprocess.check_output(
            ["z3", "-in", "-smt2"], input=fs_step + fs_check, text=True
        )
        if fs_ans.split() != ["unsat"]:
            raise RuntimeError(f"four-state shift mismatch: {fs_ans}")


if __name__ == "__main__":
    main()
