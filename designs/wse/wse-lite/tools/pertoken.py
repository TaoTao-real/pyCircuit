"""Generate zero-model-change Single-Token Decode (batch=1, seq_len=1) workloads for WSE-Lite.

Models a 32-rank (4x8 active mesh) Transformer per-token Decode pipeline using only
the existing WSE-Lite communication opcodes (1..6) and local streaming ADD core:
  1. Opcode 1 (Copy, arm=kv_wait_arm): Intra-row AllGather (row_count=1, 192 B/rank -> 1536 B)
     overlapped with local SWA/KV-cache streaming ADD (4096 B) and cold-page wait window.
  2. Opcode 5 (Copy): Intra-column AllGather (row_count=1, 1536 B -> full 6144 B token state).
  3. Opcode 7 (Local ADD): Full-hidden FFN streaming compute (6144 B -> 0xa000..0xb800).
  4. Opcode 2 (Fused Reduce L1): Intra-row pairwise reduction (odd -> even, 192 B).
  5. Opcode 3 (Fused Reduce L2): Intra-row tree reduction (col 2->0, 6->4, 192 B).
  6. Opcode 4 (Fused Reduce L3): Intra-row tree reduction (col 4->0, 192 B).
  7. Opcode 6 (Copy): Row-root residual broadcast (col 0 -> cols 0..7, writing back 0x0000..0x00c0
     as the exact input token activation shard of the next Transformer layer).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from tools.schedule import ARM, PAYLOAD, REDUCE_TAIL, schedule

COLS = 8
ACTIVE_ROWS = 4
ACTIVE_NODES = ACTIVE_ROWS * COLS
MEMBERS_MASK = (1 << ACTIVE_NODES) - 1

ACT_SHARD = 0x0000
ROW_BUF = 0x2000
FULL_ACT = 0x4000
RED_ROW1 = 0x7000
RED_ROW2 = 0x7400
RED_ROOT = 0x7800
FFN_TMP = 0xA000
KV_LHS = 0x10000
KV_RHS = 0x12000
KV_OUT = 0x14000
W_FFN = 0x18000

WORKLOAD_HEADER = (
    "# round node opcode red_op dtype members routebits src_addr dst_addr "
    "row_count row_bytes src_stride dst_stride rx_base rx_capacity local_addr\n"
    "# round node ADD lhs rhs dst bytes"
)


def _tree_line_route(sender: int, receiver: int) -> int:
    """Build acyclic horizontal P-tree from sender to receiver (sender > receiver in same row)."""

    assert sender // COLS == receiver // COLS and sender > receiver
    route = 0
    for node in range(receiver, sender + 1):
        route |= 2 << (2 * node)
    route |= 1 << (2 * receiver)
    return route


def _align4k(n: int) -> int:
    return (n + 4095) & ~4095


def generate_pertoken_decode(
    *,
    layers: int = 1,
    shard_bytes: int = 192,
    kv_stream_bytes: int = 4096,
    kv_wait_arm: int = 48,
    reload_interval: int = 8,
    ffn_stream_bytes: int | None = None,
) -> tuple[str, str, dict[str, object]]:
    """Return (workload_tsv, calreg_tsv, lifecycle_manifest) for L single-token layers."""

    if layers < 1:
        raise ValueError("layers must be >= 1")
    if shard_bytes <= 0 or shard_bytes % 4 != 0:
        raise ValueError("shard_bytes must be a positive multiple of 4")
    if kv_stream_bytes <= 0 or kv_stream_bytes % 4 != 0:
        raise ValueError("kv_stream_bytes must be a positive multiple of 4")
    if kv_wait_arm < ARM:
        raise ValueError(f"kv_wait_arm must be >= {ARM}")

    row_block = shard_bytes * COLS
    full_hidden = row_block * ACTIVE_ROWS
    eff_ffn_bytes = full_hidden if ffn_stream_bytes is None else ffn_stream_bytes
    if eff_ffn_bytes < 2 * shard_bytes or eff_ffn_bytes % 4 != 0:
        raise ValueError(
            "ffn_stream_bytes must be >= 2*shard_bytes and a multiple of 4"
        )

    large_layout = kv_stream_bytes > 0x2000 or eff_ffn_bytes != full_hidden
    if not large_layout:
        kv_lhs, kv_rhs, kv_out = KV_LHS, KV_RHS, KV_OUT
        ffn_lhs, ffn_rhs, ffn_tmp = FULL_ACT, W_FFN, FFN_TMP
    else:
        kv_span = _align4k(kv_stream_bytes)
        ffn_span = _align4k(eff_ffn_bytes)
        kv_lhs = 0x100000
        kv_rhs = kv_lhs + kv_span
        kv_out = kv_rhs + kv_span
        ffn_lhs = kv_out + kv_span
        ffn_rhs = ffn_lhs + ffn_span
        ffn_tmp = ffn_rhs + ffn_span
    members_hex = hex(MEMBERS_MASK)

    w_lines: list[str] = [WORKLOAD_HEADER]
    # Pre-collect one canonical layer's tasks per opcode (1..6) for CalReg compilation.
    opcode_tasks: dict[int, list[tuple[int, int, int, int]]] = {
        op: [] for op in (1, 2, 3, 4, 5, 6)
    }

    rnd = 0
    for layer in range(layers):
        record_cal = layer == 0

        # Round 1: Opcode 1 — Row AllGather (row_count=1) + Overlapped SWA/KV streaming ADD.
        rnd += 1
        for row in range(ACTIVE_ROWS):
            group = range(row * COLS, (row + 1) * COLS)
            route = sum(3 << (2 * n) for n in group)
            for col, node in enumerate(group):
                dst = ROW_BUF + col * shard_bytes
                w_lines.append(
                    f"{rnd}\t{node}\t1\t0\t0\t{members_hex}\t{hex(route)}\t"
                    f"{hex(ACT_SHARD)}\t{hex(dst)}\t1\t{shard_bytes}\t{shard_bytes}\t"
                    f"{row_block}\t{hex(ROW_BUF)}\t{row_block}"
                )
                w_lines.append(
                    f"{rnd}\t{node}\tADD\t{hex(kv_lhs)}\t{hex(kv_rhs)}\t"
                    f"{hex(kv_out)}\t{kv_stream_bytes}"
                )
                if record_cal:
                    opcode_tasks[1].append((node, route, 1, shard_bytes))

        # Round 2: Opcode 5 — Column AllGather (row_count=1, 1536 B -> 6144 B full token).
        rnd += 1
        for col in range(COLS):
            group = [row * COLS + col for row in range(ACTIVE_ROWS)]
            route = sum(3 << (2 * n) for n in group)
            for row, node in enumerate(group):
                dst = FULL_ACT + row * row_block
                w_lines.append(
                    f"{rnd}\t{node}\t5\t0\t0\t{members_hex}\t{hex(route)}\t"
                    f"{hex(ROW_BUF)}\t{hex(dst)}\t1\t{row_block}\t{row_block}\t"
                    f"{full_hidden}\t{hex(FULL_ACT)}\t{full_hidden}"
                )
                if record_cal:
                    opcode_tasks[5].append((node, route, 1, row_block))

        # Round 3: Opcode 7 (implicit local-only ADD) — Full-hidden FFN streaming compute.
        rnd += 1
        for node in range(ACTIVE_NODES):
            w_lines.append(
                f"{rnd}\t{node}\tADD\t{hex(ffn_lhs)}\t{hex(ffn_rhs)}\t"
                f"{hex(ffn_tmp)}\t{eff_ffn_bytes}"
            )

        # Round 4: Opcode 2 (Fused Reduce L1) — odd cols (1,3,5,7) -> even cols (0,2,4,6).
        rnd += 1
        for row in range(ACTIVE_ROWS):
            for col in (1, 3, 5, 7):
                sender = row * COLS + col
                recv = sender - 1
                route = _tree_line_route(sender, recv)
                w_lines.append(
                    f"{rnd}\t{sender}\t2\t1\t1\t{members_hex}\t{hex(route)}\t"
                    f"{hex(ffn_tmp)}\t{hex(RED_ROW1)}\t1\t{shard_bytes}\t{shard_bytes}\t"
                    f"{shard_bytes}\t{hex(RED_ROW1)}\t{shard_bytes}\t0x0"
                )
                w_lines.append(
                    f"{rnd}\t{recv}\t2\t1\t1\t{members_hex}\t0x0\t0x0\t0x0\t0\t0\t0\t0\t"
                    f"{hex(RED_ROW1)}\t{shard_bytes}\t{hex(ffn_tmp + shard_bytes)}"
                )
                if record_cal:
                    opcode_tasks[2].append((sender, route, 1, shard_bytes))

        # Round 5: Opcode 3 (Fused Reduce L2) — cols (2,6) -> cols (0,4).
        rnd += 1
        for row in range(ACTIVE_ROWS):
            for col in (2, 6):
                sender = row * COLS + col
                recv = sender - 2
                route = _tree_line_route(sender, recv)
                w_lines.append(
                    f"{rnd}\t{sender}\t3\t1\t1\t{members_hex}\t{hex(route)}\t"
                    f"{hex(RED_ROW1)}\t{hex(RED_ROW2)}\t1\t{shard_bytes}\t{shard_bytes}\t"
                    f"{shard_bytes}\t{hex(RED_ROW2)}\t{shard_bytes}\t0x0"
                )
                w_lines.append(
                    f"{rnd}\t{recv}\t3\t1\t1\t{members_hex}\t0x0\t0x0\t0x0\t0\t0\t0\t0\t"
                    f"{hex(RED_ROW2)}\t{shard_bytes}\t{hex(RED_ROW1)}"
                )
                if record_cal:
                    opcode_tasks[3].append((sender, route, 1, shard_bytes))

        # Round 6: Opcode 4 (Fused Reduce L3) — col 4 -> col 0.
        rnd += 1
        for row in range(ACTIVE_ROWS):
            sender = row * COLS + 4
            recv = row * COLS + 0
            route = _tree_line_route(sender, recv)
            w_lines.append(
                f"{rnd}\t{sender}\t4\t1\t1\t{members_hex}\t{hex(route)}\t"
                f"{hex(RED_ROW2)}\t{hex(RED_ROOT)}\t1\t{shard_bytes}\t{shard_bytes}\t"
                f"{shard_bytes}\t{hex(RED_ROOT)}\t{shard_bytes}\t0x0"
            )
            w_lines.append(
                f"{rnd}\t{recv}\t4\t1\t1\t{members_hex}\t0x0\t0x0\t0x0\t0\t0\t0\t0\t"
                f"{hex(RED_ROOT)}\t{shard_bytes}\t{hex(RED_ROW2)}"
            )
            if record_cal:
                opcode_tasks[4].append((sender, route, 1, shard_bytes))

        # Round 7: Opcode 6 (Copy) — Row-root broadcast back to ACT_SHARD (0x0000..0x00c0).
        rnd += 1
        for row in range(ACTIVE_ROWS):
            group = range(row * COLS, (row + 1) * COLS)
            root = row * COLS
            route = sum(3 << (2 * n) for n in group)
            w_lines.append(
                f"{rnd}\t{root}\t6\t0\t0\t{members_hex}\t{hex(route)}\t"
                f"{hex(RED_ROOT)}\t{hex(ACT_SHARD)}\t1\t{shard_bytes}\t{shard_bytes}\t"
                f"{shard_bytes}\t{hex(ACT_SHARD)}\t{shard_bytes}"
            )
            for peer in range(row * COLS + 1, (row + 1) * COLS):
                w_lines.append(
                    f"{rnd}\t{peer}\t6\t0\t0\t{members_hex}\t0x0\t0x0\t0x0\t0\t0\t0\t0\t"
                    f"{hex(ACT_SHARD)}\t{shard_bytes}"
                )
            if record_cal:
                opcode_tasks[6].append((root, route, 1, shard_bytes))

    # Build deterministic CalReg image for opcodes 1..6 (shifting opcode 1 by kv_wait_arm - ARM).
    cal_block: list[str] = []
    for opcode in (1, 2, 3, 4, 5, 6):
        tables, deadline = schedule(opcode_tasks[opcode])
        arm_cycles = kv_wait_arm if opcode == 1 else ARM
        shift = arm_cycles - ARM
        if 2 <= opcode <= 4:
            deadline += REDUCE_TAIL
        deadline += shift
        if opcode == 1:
            deadline = max(
                deadline,
                arm_cycles + (kv_stream_bytes + PAYLOAD - 1) // PAYLOAD + 64,
            )
        cal_block.append(
            f"schedule\t{opcode}\t{MEMBERS_MASK:#x}\t{arm_cycles}\t{deadline}"
        )
        for node, table in sorted(tables.items()):
            for tick, duration, source, ports in table:
                cal_block.append(
                    f"window\t{node}\t{tick + shift}\t{duration}\t{source}\t{ports}"
                )

    c_lines = [
        "# load first_round",
        "# schedule opcode members arm deadline",
        "# window node start duration source ports",
    ]
    load_rounds = [1]
    if reload_interval > 0:
        load_rounds = [1 + 7 * k for k in range(0, layers, reload_interval)]
    for first_round in load_rounds:
        c_lines.append(f"load\t{first_round}")
        c_lines.extend(cal_block)

    initial_regions = {
        str(node): [
            {
                "name": "token_activation_shard",
                "start": ACT_SHARD,
                "bytes": shard_bytes,
            },
            {"name": "swa_kv_cache_lhs", "start": kv_lhs, "bytes": kv_stream_bytes},
            {"name": "swa_kv_cache_rhs", "start": kv_rhs, "bytes": kv_stream_bytes},
            {"name": "ffn_weight_slice", "start": ffn_rhs, "bytes": eff_ffn_bytes},
            *(
                [
                    {
                        "name": "ffn_proj_lhs_slice",
                        "start": ffn_lhs,
                        "bytes": eff_ffn_bytes,
                    }
                ]
                if large_layout
                else []
            ),
        ]
        for node in range(ACTIVE_NODES)
    }
    final_outputs = {
        str(node): [
            {
                "name": "next_token_hidden_shard",
                "start": ACT_SHARD,
                "bytes": shard_bytes,
            }
        ]
        for node in range(ACTIVE_NODES)
    }
    manifest: dict[str, object] = {
        "schema": "wse-lite-pertoken-lifecycle-v1",
        "batch_size": 1,
        "seq_len": 1,
        "row_count": 1,
        "layers": layers,
        "rounds_per_layer": 7,
        "total_rounds": rnd,
        "calreg_loads": len(load_rounds),
        "active_nodes": ACTIVE_NODES,
        "shard_bytes": shard_bytes,
        "hidden_bytes": full_hidden,
        "ffn_stream_bytes": eff_ffn_bytes,
        "kv_stream_bytes": kv_stream_bytes,
        "kv_wait_arm_cycles": kv_wait_arm,
        "payload_bytes_per_flit": PAYLOAD,
        "initial_regions": initial_regions,
        "final_outputs": final_outputs,
    }
    return "\n".join(w_lines) + "\n", "\n".join(c_lines) + "\n", manifest


def write_pertoken_case(
    out_dir: Path,
    *,
    layers: int = 1,
    shard_bytes: int = 192,
    kv_stream_bytes: int = 4096,
    kv_wait_arm: int = 48,
    reload_interval: int = 8,
    ffn_stream_bytes: int | None = None,
) -> dict[str, object]:
    out_dir.mkdir(parents=True, exist_ok=True)
    workload_tsv, calreg_tsv, manifest = generate_pertoken_decode(
        layers=layers,
        shard_bytes=shard_bytes,
        kv_stream_bytes=kv_stream_bytes,
        kv_wait_arm=kv_wait_arm,
        reload_interval=reload_interval,
        ffn_stream_bytes=ffn_stream_bytes,
    )
    (out_dir / "workload.tsv").write_text(workload_tsv, encoding="utf-8")
    (out_dir / "calreg.tsv").write_text(calreg_tsv, encoding="utf-8")
    (out_dir / "lifecycle.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )
    return manifest


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--layers", type=int, default=1)
    parser.add_argument("--shard-bytes", type=int, default=192)
    parser.add_argument("--kv-stream-bytes", type=int, default=4096)
    parser.add_argument("--ffn-stream-bytes", type=int, default=None)
    parser.add_argument("--kv-wait-arm", type=int, default=48)
    parser.add_argument(
        "--reload-interval",
        type=int,
        default=8,
        help="Reload CalReg every N layers (0 = single resident load at round 1)",
    )
    args = parser.parse_args(argv)
    manifest = write_pertoken_case(
        args.out_dir,
        layers=args.layers,
        shard_bytes=args.shard_bytes,
        kv_stream_bytes=args.kv_stream_bytes,
        kv_wait_arm=args.kv_wait_arm,
        reload_interval=args.reload_interval,
        ffn_stream_bytes=args.ffn_stream_bytes,
    )
    print(
        json.dumps(
            {k: v for k, v in manifest.items() if not isinstance(v, dict)}, indent=2
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
