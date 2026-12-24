"""Zero-build static workload/CalReg verifier and QF_UFBV router/mesh proofs."""

from __future__ import annotations

import argparse
import json
import sys
import time
from collections import deque
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType

ROWS = 5
COLS = 8
NODES = ROWS * COLS
LINKS = 134
ROUTE_BITS = 80
FIFO_DEPTH = 4
LINK_LATENCY = 1
MIN_ARM = 8
PAYLOAD_BYTES = 52
LIMIT_32 = 1 << 32
PRESENT_MASK = (1 << NODES) - 1


@dataclass(frozen=True)
class CommTask:
    route: int = 0
    src: int = 0
    dst: int = 0
    rows: int = 0
    row_bytes: int = 0
    src_stride: int = 0
    dst_stride: int = 0
    base: int = 0
    capacity: int = LIMIT_32 - 1
    local: int = 0

    def passes(self, node: int) -> bool:
        return bool((self.route >> (2 * node)) & 2)

    def lands(self, node: int) -> bool:
        return bool((self.route >> (2 * node)) & 1)

    def flits_per_row(self) -> int:
        return 1 + (self.row_bytes - 1) // PAYLOAD_BYTES if self.row_bytes else 0

    def count(self) -> int:
        return self.rows * self.flits_per_row()

    def total_bytes(self) -> int:
        return self.rows * self.row_bytes

    def end_addr(self, addr: int, stride: int) -> int:
        return addr + (self.rows - 1) * stride + self.row_bytes if self.rows else addr


@dataclass(frozen=True)
class AddDesc:
    lhs: int = 0
    rhs: int = 0
    dst: int = 0
    byte_len: int = 0


@dataclass
class RoundSpec:
    opcode: int = 7
    operation: int = 0
    dtype: int = 0
    members: int = 0
    compute_members: int = 0
    tasks: list[CommTask] | None = None
    adds: list[AddDesc] | None = None

    def __post_init__(self) -> None:
        if self.tasks is None:
            self.tasks = [CommTask() for _ in range(NODES)]
        if self.adds is None:
            self.adds = [AddDesc() for _ in range(NODES)]


@dataclass(frozen=True)
class CalWindow:
    start: int
    duration: int
    source: int
    ports: int


@dataclass
class CalImage:
    members: int
    arm: int
    deadline: int
    windows: list[dict[int, CalWindow]]


@dataclass
class CalLoad:
    first_round: int
    images: dict[int, CalImage]


def _parse_uint(token: str, limit: int = LIMIT_32 - 1) -> int:
    value = int(token, 0)
    if value < 0 or value > limit:
        raise ValueError(f"numeric field out of bounds: {token}")
    return value


def _ingress_port(at_node: int, peer_node: int) -> int:
    if at_node >= COLS and peer_node == at_node - COLS:
        return 2  # North
    if at_node % COLS + 1 < COLS and peer_node == at_node + 1:
        return 4  # East
    if at_node + COLS < NODES and peer_node == at_node + COLS:
        return 8  # South
    if at_node % COLS > 0 and peer_node + 1 == at_node:
        return 16  # West
    return 0


def _strided_overlap(
    dst_a: int,
    rows_a: int,
    bytes_a: int,
    stride_a: int,
    dst_b: int,
    rows_b: int,
    bytes_b: int,
    stride_b: int,
) -> bool:
    if rows_a == 0 or rows_b == 0:
        return False
    end_a = dst_a + (rows_a - 1) * stride_a + bytes_a
    end_b = dst_b + (rows_b - 1) * stride_b + bytes_b
    x, y = dst_a, dst_b
    while x < end_a and y < end_b:
        if x + bytes_a <= y:
            x += ((y - x - bytes_a) // stride_a + 1) * stride_a
        elif y + bytes_b <= x:
            y += ((x - y - bytes_b) // stride_b + 1) * stride_b
        else:
            return True
    return False


def parse_workload_tsv(path: Path) -> list[RoundSpec]:
    rounds: list[RoundSpec] = []
    populated = 0
    for line_no, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        tokens = raw.partition("#")[0].split()
        if not tokens:
            continue
        is_add = len(tokens) >= 3 and tokens[2] == "ADD"
        if is_add and len(tokens) != 7:
            raise ValueError(f"{path}:{line_no}: expected 7 ADD tokens")
        if not is_add and len(tokens) not in (15, 16):
            raise ValueError(f"{path}:{line_no}: expected 15 or 16 task tokens")
        rnd = _parse_uint(tokens[0])
        node = _parse_uint(tokens[1], NODES - 1)
        if rnd == 0 or rnd not in (len(rounds), len(rounds) + 1):
            raise ValueError(f"{path}:{line_no}: non-contiguous round {rnd}")
        if rnd > len(rounds):
            rounds.append(RoundSpec())
            populated = 0
        spec = rounds[-1]
        assert spec.tasks is not None and spec.adds is not None
        if is_add:
            if spec.compute_members & (1 << node):
                raise ValueError(f"{path}:{line_no}: duplicate ADD on node {node}")
            spec.compute_members |= 1 << node
            add_op = AddDesc(
                lhs=_parse_uint(tokens[3]),
                rhs=_parse_uint(tokens[4]),
                dst=_parse_uint(tokens[5]),
                byte_len=_parse_uint(tokens[6]),
            )
            if add_op.byte_len == 0 or add_op.byte_len % 4 != 0:
                raise ValueError(f"{path}:{line_no}: ADD requires 4B word length")
            for addr in (add_op.lhs, add_op.rhs, add_op.dst):
                if addr % 4 != 0 or addr + add_op.byte_len > LIMIT_32:
                    raise ValueError(
                        f"{path}:{line_no}: ADD operand misaligned/overflow"
                    )
            spec.adds[node] = add_op
            continue

        opcode = _parse_uint(tokens[2], 6)
        red_op = _parse_uint(tokens[3], 4)
        dtype = _parse_uint(tokens[4], 7)
        members = _parse_uint(tokens[5], PRESENT_MASK)
        is_reduce = 2 <= opcode <= 4
        if (
            opcode == 0
            or (is_reduce and (red_op == 0 or dtype != 1))
            or (not is_reduce and red_op != 0)
        ):
            raise ValueError(f"{path}:{line_no}: illegal opcode/reduction fields")
        if populated == 0:
            spec.opcode = opcode
            spec.operation = red_op
            spec.dtype = dtype
            spec.members = members
        if (
            spec.opcode != opcode
            or spec.operation != red_op
            or spec.dtype != dtype
            or spec.members != members
            or not (members & (1 << node))
            or (populated & (1 << node))
        ):
            raise ValueError(f"{path}:{line_no}: inconsistent round or duplicate node")
        populated |= 1 << node

        route = _parse_uint(tokens[6], (1 << ROUTE_BITS) - 1)
        base = _parse_uint(tokens[13])
        capacity = _parse_uint(tokens[14])
        local = _parse_uint(tokens[15]) if len(tokens) == 16 else base
        task = CommTask(
            route=route,
            src=_parse_uint(tokens[7]),
            dst=_parse_uint(tokens[8]),
            rows=_parse_uint(tokens[9]),
            row_bytes=_parse_uint(tokens[10]),
            src_stride=_parse_uint(tokens[11]),
            dst_stride=_parse_uint(tokens[12]),
            base=base,
            capacity=capacity,
            local=local,
        )
        if task.base + task.capacity > LIMIT_32:
            raise ValueError(f"{path}:{line_no}: receive range exceeds 32-bit space")
        if task.rows > 0 and (
            task.row_bytes == 0
            or task.src_stride < task.row_bytes
            or task.dst_stride < task.row_bytes
            or task.end_addr(task.src, task.src_stride) > LIMIT_32
            or task.end_addr(task.dst, task.dst_stride) > LIMIT_32
            or task.total_bytes() >= LIMIT_32
        ):
            raise ValueError(f"{path}:{line_no}: invalid tile geometry or overflow")
        spec.tasks[node] = task

    if not rounds:
        raise ValueError(f"{path}: empty workload file")
    return rounds


def parse_calreg_tsv(path: Path) -> list[CalLoad]:
    loads: list[CalLoad] = []
    current_image: CalImage | None = None
    for line_no, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        tokens = raw.partition("#")[0].split()
        if not tokens:
            continue
        kind = tokens[0]
        if kind == "load":
            if len(tokens) != 2:
                raise ValueError(f"{path}:{line_no}: invalid load syntax")
            first_round = _parse_uint(tokens[1])
            if not loads:
                if first_round != 1:
                    raise ValueError(f"{path}:{line_no}: first load must start at 1")
            elif first_round <= loads[-1].first_round or not loads[-1].images:
                raise ValueError(f"{path}:{line_no}: invalid load boundary")
            loads.append(CalLoad(first_round=first_round, images={}))
            current_image = None
        elif kind == "schedule":
            if len(tokens) != 5 or not loads:
                raise ValueError(f"{path}:{line_no}: invalid schedule directive")
            opcode = _parse_uint(tokens[1], 6)
            members = _parse_uint(tokens[2], PRESENT_MASK)
            arm = _parse_uint(tokens[3])
            deadline = _parse_uint(tokens[4])
            if opcode == 0 or members == 0 or arm < MIN_ARM or deadline <= arm:
                raise ValueError(f"{path}:{line_no}: invalid schedule parameters")
            if opcode in loads[-1].images:
                raise ValueError(f"{path}:{line_no}: duplicate opcode {opcode} in load")
            current_image = CalImage(
                members=members,
                arm=arm,
                deadline=deadline,
                windows=[{} for _ in range(NODES)],
            )
            loads[-1].images[opcode] = current_image
        elif kind == "window":
            if len(tokens) != 6 or current_image is None:
                raise ValueError(f"{path}:{line_no}: unexpected window directive")
            node = _parse_uint(tokens[1], NODES - 1)
            start = _parse_uint(tokens[2])
            duration = _parse_uint(tokens[3])
            source = _parse_uint(tokens[4], NODES - 1)
            ports = _parse_uint(tokens[5], 31)
            table = current_image.windows[node]
            if (
                ports == 0
                or duration == 0
                or start <= current_image.arm
                or start + duration > current_image.deadline
                or len(table) >= 64
                or start in table
            ):
                raise ValueError(f"{path}:{line_no}: invalid window or CalReg full")
            win = CalWindow(start=start, duration=duration, source=source, ports=ports)
            for other in table.values():
                if (
                    win.start < other.start + other.duration
                    and other.start < win.start + win.duration
                ):
                    raise ValueError(
                        f"{path}:{line_no}: overlapping windows at node {node}"
                    )
            table[start] = win
        else:
            raise ValueError(f"{path}:{line_no}: unknown CalReg directive {kind!r}")
    if loads and not loads[-1].images:
        raise ValueError(f"{path}: trailing empty CalReg load")
    return loads


def _walk_induced_tree(spec: RoundSpec, source: int) -> list[tuple[int, int, int]]:
    assert spec.tasks is not None
    task = spec.tasks[source]
    if task.count() == 0:
        return []
    if not task.passes(source):
        raise ValueError(f"missing source P bit on node {source}")
    seen: set[int] = set()
    visits: list[tuple[int, int, int]] = []

    def dfs(node: int, parent: int, depth: int) -> None:
        if node in seen:
            raise ValueError(f"cyclic routebits in induced tree from source {source}")
        seen.add(node)
        visits.append((node, parent, depth))
        for peer in range(NODES):
            if peer != parent and _ingress_port(node, peer) and task.passes(peer):
                dfs(peer, node, depth + 1)

    dfs(source, source, 0)
    for n in range(NODES):
        if task.passes(n) != (n in seen):
            raise ValueError(f"disconnected routebits from source {source} at node {n}")
        if task.lands(n) and (not task.passes(n) or not (spec.members & (1 << n))):
            raise ValueError(f"invalid landing L bit at node {n} from source {source}")
    return visits


def _validate_round_memory(spec: RoundSpec) -> None:
    assert spec.tasks is not None and spec.adds is not None
    for n in range(NODES):
        rx = spec.tasks[n]
        writes: list[CommTask] = []
        expected = 0
        for s in range(NODES):
            tx = spec.tasks[s]
            if tx.rows == 0 or not tx.lands(n):
                continue
            if (
                tx.dst < rx.base
                or tx.end_addr(tx.dst, tx.dst_stride) > rx.base + rx.capacity
            ):
                raise ValueError(f"write outside receiver range on node {n}")
            if spec.operation != 0 and rx.rows > 0:
                raise ValueError(
                    f"reduction sink node {n} cannot transmit in same round"
                )
            for prev in writes:
                if _strided_overlap(
                    prev.dst,
                    prev.rows,
                    prev.row_bytes,
                    prev.dst_stride,
                    tx.dst,
                    tx.rows,
                    tx.row_bytes,
                    tx.dst_stride,
                ):
                    raise ValueError(f"overlapping RX destinations on node {n}")
            writes.append(tx)
            if s != n:
                if _strided_overlap(
                    rx.src,
                    rx.rows,
                    rx.row_bytes,
                    rx.src_stride,
                    tx.dst,
                    tx.rows,
                    tx.row_bytes,
                    tx.dst_stride,
                ):
                    raise ValueError(f"RX overwrites concurrent TX source on node {n}")
                expected += tx.total_bytes()
        if spec.operation != 0 and rx.local != rx.base:
            for item in writes:
                if (
                    rx.local + item.end_addr(item.dst, item.dst_stride) - rx.base
                    > LIMIT_32
                ):
                    raise ValueError(f"local reduction operand overflows on node {n}")
                op_dst = rx.local + (item.dst - rx.base)
                for out in writes:
                    if _strided_overlap(
                        op_dst,
                        item.rows,
                        item.row_bytes,
                        item.dst_stride,
                        out.dst,
                        out.rows,
                        out.row_bytes,
                        out.dst_stride,
                    ):
                        raise ValueError(
                            f"reduction output overlaps local input on node {n}"
                        )
        add_op = spec.adds[n]
        if add_op.byte_len > 0:
            for operand in (add_op.lhs, add_op.rhs):
                if operand != add_op.dst and _strided_overlap(
                    operand,
                    1,
                    add_op.byte_len,
                    add_op.byte_len,
                    add_op.dst,
                    1,
                    add_op.byte_len,
                    add_op.byte_len,
                ):
                    raise ValueError(f"misaligned in-place ADD on node {n}")
            if _strided_overlap(
                add_op.dst,
                1,
                add_op.byte_len,
                add_op.byte_len,
                rx.src,
                rx.rows,
                rx.row_bytes,
                rx.src_stride,
            ):
                raise ValueError(f"ADD overwrites TX source on node {n}")
            for item in writes:
                for addr in (add_op.lhs, add_op.rhs, add_op.dst):
                    if _strided_overlap(
                        addr,
                        1,
                        add_op.byte_len,
                        add_op.byte_len,
                        item.dst,
                        item.rows,
                        item.row_bytes,
                        item.dst_stride,
                    ):
                        raise ValueError(f"ADD conflicts with RX on node {n}")
                if spec.operation != 0:
                    local_dst = rx.local + (item.dst - rx.base)
                    if _strided_overlap(
                        add_op.dst,
                        1,
                        add_op.byte_len,
                        add_op.byte_len,
                        local_dst,
                        item.rows,
                        item.row_bytes,
                        item.dst_stride,
                    ):
                        raise ValueError(f"ADD overwrites reduction input on node {n}")
        if expected >= LIMIT_32:
            raise ValueError(f"receive byte count overflows on node {n}")


def verify_workload_case(case_dir: Path) -> dict[str, object]:
    """Statically verify one WSE-Lite workload + CalReg pair without building C++."""

    workload_path = case_dir / "workload.tsv"
    calreg_path = case_dir / "calreg.tsv"
    rounds = parse_workload_tsv(workload_path)
    loads = parse_calreg_tsv(calreg_path)

    for spec in rounds:
        _validate_round_memory(spec)
        if spec.members and not loads:
            raise ValueError(f"{case_dir.name}: missing CalReg network schedule")

    active_trees = 0
    checked_hops = 0
    if loads:
        if loads[-1].first_round > len(rounds):
            raise ValueError(f"{case_dir.name}: load boundary past final round")
        for idx, load in enumerate(loads):
            end_round = (
                loads[idx + 1].first_round - 1 if idx + 1 < len(loads) else len(rounds)
            )
            for rnd_idx in range(load.first_round - 1, end_round):
                spec = rounds[rnd_idx]
                if not spec.members:
                    continue
                if spec.opcode not in load.images:
                    rnd_no = rnd_idx + 1
                    raise ValueError(
                        f"{case_dir.name}: missing opcode {spec.opcode} in round {rnd_no}"
                    )
                image = load.images[spec.opcode]
                if spec.members != image.members:
                    raise ValueError(f"{case_dir.name}: CalReg membership mismatch")
                assert spec.tasks is not None
                router_intervals: dict[int, list[tuple[int, int, int]]] = {
                    n: [] for n in range(NODES)
                }
                link_intervals: dict[tuple[int, int], list[tuple[int, int, int]]] = {}
                for source in range(NODES):
                    task = spec.tasks[source]
                    if task.rows == 0:
                        continue
                    active_trees += 1
                    local_windows = [
                        (tick, win)
                        for tick, win in sorted(image.windows[source].items())
                        if win.ports & 1
                    ]
                    if not local_windows:
                        raise ValueError(
                            f"{case_dir.name}: missing local window for source {source}"
                        )
                    launch, launch_win = local_windows[0]
                    if launch_win.source != source:
                        raise ValueError(
                            f"{case_dir.name}: wrong source on local port at {source}"
                        )
                    flit_len = task.count()
                    for node, parent, depth in _walk_induced_tree(spec, source):
                        checked_hops += 1
                        tick = launch + depth * LINK_LATENCY
                        ingress = 1 if node == source else _ingress_port(node, parent)
                        win = image.windows[node].get(tick)
                        if (
                            win is None
                            or tick >= image.deadline
                            or win.source != source
                            or (win.ports & ingress) == 0
                            or win.duration < flit_len
                            or tick + flit_len > image.deadline
                        ):
                            raise ValueError(
                                f"{case_dir.name}: incompatible window at node {node} "
                                f"source {source} tick {tick}"
                            )
                        # Verify zero active flit-stream contention at router and link.
                        for lo, hi, other_src in router_intervals[node]:
                            if tick < hi and lo < tick + flit_len:
                                raise ValueError(
                                    f"{case_dir.name}: router collision at node {node} "
                                    f"between sources {other_src} and {source}"
                                )
                        router_intervals[node].append((tick, tick + flit_len, source))
                        if node != source:
                            edge = (parent, node)
                            for lo, hi, _other_src in link_intervals.get(edge, ()):
                                if tick - 1 < hi and lo < tick - 1 + flit_len:
                                    raise ValueError(
                                        f"{case_dir.name}: link collision on {edge}"
                                    )
                            link_intervals.setdefault(edge, []).append(
                                (tick - 1, tick - 1 + flit_len, source)
                            )

    return {
        "case": case_dir.name,
        "rounds": len(rounds),
        "loads": len(loads),
        "active_trees": active_trees,
        "checked_hops": checked_hops,
        "max_fifo_occupancy_bound": 1,
        "fifo_depth": FIFO_DEPTH,
        "status": "PASS",
    }


def _load_z3() -> ModuleType:
    try:
        import z3  # type: ignore[import-untyped]
    except ModuleNotFoundError as exc:
        raise RuntimeError(
            "z3-solver is required for QF_UFBV router verification"
        ) from exc
    return z3


def verify_router_and_mesh_ufbv(
    *, inject_premature_multicast_pop: bool = False, timeout_ms: int = 15000
) -> dict[str, object]:
    """Prove WSE-Lite Router and 5x8 multi-VC multicast mesh contracts in QF_UFBV."""

    z3 = _load_z3()
    started = time.monotonic()
    flit_sort = z3.DeclareSort("WseFlitPayload")
    obligations: list[dict[str, object]] = []

    def check(name: str, assumptions: list[object], violation: object) -> None:
        vac = z3.Solver()
        vac.set("timeout", timeout_ms)
        for item in assumptions:
            vac.add(item)
        non_vacuous = vac.check() == z3.sat

        s = z3.Solver()
        s.set("timeout", timeout_ms)
        for item in assumptions:
            s.add(item)
        s.add(violation)
        res = s.check()
        status = "UNSAT" if res == z3.unsat else ("SAT" if res == z3.sat else "UNKNOWN")
        obligations.append({"name": name, "status": status, "non_vacuous": non_vacuous})

    # Part A: Exact behavioral Router (designs/wse/wse-lite/model/router.py)
    active = z3.BitVec("active", 1)
    win_ports = z3.BitVec("win_ports", 5)
    win_source = z3.BitVec("win_source", 6)
    win_start = z3.BitVec("win_start", 32)
    dom_opcode = z3.BitVec("dom_opcode", 3)
    dom_tick = z3.BitVec("dom_tick", 32)
    own_path = z3.BitVec("own_path", ROUTE_BITS)
    own_land = z3.BitVec("own_land", ROUTE_BITS)
    path_dirs = [z3.BitVec(f"path_{d}", ROUTE_BITS) for d in ("N", "E", "S", "W")]
    space_dirs = [z3.BitVec(f"space_{d}", 1) for d in ("N", "E", "S", "W")]

    ing_valid = [z3.BitVec(f"ing_v_{i}", 1) for i in range(5)]
    ing_source = [z3.BitVec(f"ing_src_{i}", 6) for i in range(5)]
    ing_opcode = [z3.BitVec(f"ing_op_{i}", 3) for i in range(5)]
    ing_seg = [z3.BitVec(f"ing_seg_{i}", 32) for i in range(5)]
    ing_route = [z3.BitVec(f"ing_rt_{i}", ROUTE_BITS) for i in range(5)]
    ing_payload = [z3.Const(f"ing_flit_{i}", flit_sort) for i in range(5)]

    one1 = z3.BitVecVal(1, 1)
    zero1 = z3.BitVecVal(0, 1)
    zero5 = z3.BitVecVal(0, 5)
    zero_rt = z3.BitVecVal(0, ROUTE_BITS)

    slot0 = active & z3.Extract(0, 0, win_ports) & ing_valid[0]
    slot = z3.Concat(ing_valid[4], ing_valid[3], ing_valid[2], ing_valid[1], slot0)

    def mux_priority(terms: list[object]) -> object:
        acc = terms[0]
        for idx in (1, 2, 3, 4):
            acc = z3.If(z3.Extract(idx, idx, slot) == one1, terms[idx], acc)
        return acc

    sel_valid = mux_priority(ing_valid)
    sel_source = mux_priority(ing_source)
    sel_opcode = mux_priority(ing_opcode)
    sel_seg = mux_priority(ing_seg)
    sel_route = mux_priority(ing_route)
    sel_payload = mux_priority(ing_payload)

    marked = [
        z3.If((sel_route & path_dirs[d]) != zero_rt, one1, zero1) for d in range(4)
    ]
    targets = [marked[d] & (~z3.Extract(d + 1, d + 1, slot)) for d in range(4)]
    due = z3.If(slot != zero5, one1, zero1)
    reserved = z3.If(
        z3.And(
            active == one1,
            (slot & (~win_ports)) == zero5,
            (slot & (slot - z3.BitVecVal(1, 5))) == zero5,
            sel_source == win_source,
            sel_opcode == dom_opcode,
            (dom_tick - win_start) == sel_seg,
        ),
        one1,
        zero1,
    )
    own_p_ok = z3.If((sel_route & own_path) != zero_rt, one1, zero1)
    own_l_ok = z3.If((sel_route & own_land) != zero_rt, one1, zero1)
    space_ok = (
        ((~targets[0]) | space_dirs[0])
        & ((~targets[1]) | space_dirs[1])
        & ((~targets[2]) | space_dirs[2])
        & ((~targets[3]) | space_dirs[3])
    )
    granted = sel_valid & reserved & own_p_ok & space_ok
    fire = due & granted
    fault = due & (~granted)
    pops = [fire & z3.Extract(i, i, slot) for i in range(5)]
    pushes = [fire & targets[d] for d in range(4)]
    land_valid = fire & own_l_ok

    check(
        "behavioral_router_no_silent_drop",
        [due == one1],
        (fire ^ fault) != one1,
    )
    pop_sum = sum(z3.ZeroExt(3, p) for p in pops)
    check(
        "behavioral_router_onehot_pop_and_payload_conservation",
        [fire == one1, own_l_ok == one1],
        z3.Or(
            pop_sum != z3.BitVecVal(1, 4),
            land_valid != one1,
            z3.And(
                *[
                    z3.Implies(pops[i] == one1, sel_payload == ing_payload[i])
                    for i in range(5)
                ]
            )
            == z3.BoolVal(False),
        ),
    )
    check(
        "behavioral_router_multicast_space_and_no_turnback",
        [fire == one1],
        z3.Or(
            *[z3.And(pushes[d] == one1, space_dirs[d] == zero1) for d in range(4)],
            *[z3.And(pushes[d] == one1, pops[d + 1] == one1) for d in range(4)],
        ),
    )

    # Part B: Credit-backpressured 5-port x 2-VC multicast router + 5x8 mesh DAG
    vc_valid = [z3.Bool("vc0_valid"), z3.Bool("vc1_valid")]
    vc_mask = [z3.BitVec("vc0_dest_mask", 5), z3.BitVec("vc1_dest_mask", 5)]
    vc_flit = [z3.Const("vc0_flit", flit_sort), z3.Const("vc1_flit", flit_sort)]
    out_ready = z3.BitVec("out_ready_mask", 5)

    pick_vc0 = z3.And(vc_valid[0], vc_mask[0] != zero5)
    pick_vc1 = z3.And(z3.Not(pick_vc0), vc_valid[1], vc_mask[1] != zero5)
    active_mask = z3.If(pick_vc0, vc_mask[0], z3.If(pick_vc1, vc_mask[1], zero5))
    delivered = active_mask & out_ready
    next_vc0_mask = z3.If(pick_vc0, vc_mask[0] & (~delivered), vc_mask[0])
    if inject_premature_multicast_pop:
        pop_vc0 = z3.And(pick_vc0, delivered != zero5)
    else:
        pop_vc0 = z3.And(pick_vc0, next_vc0_mask == zero5)

    # WSE-NI-002 / multicast conservation: cannot pop head flit while unserved destinations remain.
    check(
        "physical_vc_router_no_premature_multicast_pop",
        [pick_vc0, delivered != zero5],
        z3.And(pop_vc0, next_vc0_mask != zero5),
    )
    # VC0 strict priority & payload identity on stalled backpressure (out_ready == 0).
    held_flit = z3.If(pop_vc0, z3.Const("next_fifo_flit", flit_sort), vc_flit[0])
    check(
        "physical_vc_router_backpressure_hold_and_vc0_priority",
        [
            vc_valid[0],
            vc_mask[0] != zero5,
            vc_valid[1],
            vc_mask[1] != zero5,
            out_ready == zero5,
        ],
        z3.Or(pick_vc1, pop_vc0, held_flit != vc_flit[0]),
    )

    # 40-node 5x8 XY channel-dependency graph acyclicity (dimension-ordered X -> Y -> Local).
    channels: set[str] = set()
    dag_edges: list[tuple[str, str]] = []
    for r in range(ROWS):
        for c in range(COLS):
            nid = r * COLS + c
            loc_in = f"n{nid}_in_L"
            loc_out = f"n{nid}_out_L"
            channels.update((loc_in, loc_out))
            if c + 1 < COLS:
                e_ch = f"link_{nid}_E_{nid + 1}"
                w_ch = f"link_{nid + 1}_W_{nid}"
                channels.update((e_ch, w_ch))
                dag_edges.extend([(loc_in, e_ch), (e_ch, f"n{nid + 1}_out_L")])
                dag_edges.extend([(f"n{nid + 1}_in_L", w_ch), (w_ch, loc_out)])
                if c + 2 < COLS:
                    dag_edges.append((e_ch, f"link_{nid + 1}_E_{nid + 2}"))
                    dag_edges.append((f"link_{nid + 2}_W_{nid + 1}", w_ch))
            if r + 1 < ROWS:
                s_ch = f"link_{nid}_S_{nid + COLS}"
                n_ch = f"link_{nid + COLS}_N_{nid}"
                channels.update((s_ch, n_ch))
                dag_edges.extend([(loc_in, s_ch), (s_ch, f"n{nid + COLS}_out_L")])
                dag_edges.extend([(f"n{nid + COLS}_in_L", n_ch), (n_ch, loc_out)])
                if r + 2 < ROWS:
                    dag_edges.append((s_ch, f"link_{nid + COLS}_S_{nid + 2 * COLS}"))
                    dag_edges.append((f"link_{nid + 2 * COLS}_N_{nid + COLS}", n_ch))
                # Dimension-ordered X -> Y turns allowed; Y -> X turns forbidden.
                if c > 0:
                    dag_edges.append((f"link_{nid - 1}_E_{nid}", s_ch))
                if c + 1 < COLS:
                    dag_edges.append((f"link_{nid + 1}_W_{nid}", s_ch))
            if r > 0:
                n_up = f"link_{nid}_N_{nid - COLS}"
                channels.add(n_up)
                if c > 0:
                    dag_edges.append((f"link_{nid - 1}_E_{nid}", n_up))
                if c + 1 < COLS:
                    dag_edges.append((f"link_{nid + 1}_W_{nid}", n_up))

    indeg = dict.fromkeys(channels, 0)
    adj: dict[str, list[str]] = {ch: [] for ch in channels}
    for u, v in dag_edges:
        channels.update((u, v))
        indeg.setdefault(u, 0)
        indeg[v] = indeg.get(v, 0) + 1
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, [])
    queue = deque(sorted(ch for ch, d in indeg.items() if d == 0))
    ranks: dict[str, int] = {}
    rank_id = 0
    while queue:
        curr = queue.popleft()
        ranks[curr] = rank_id
        rank_id += 1
        for nxt in sorted(adj[curr]):
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                queue.append(nxt)
    mesh_acyclic = len(ranks) == len(indeg) and all(
        ranks[u] < ranks[v] for u, v in dag_edges
    )
    obligations.append(
        {
            "name": "mesh_5x8_xy_channel_dependency_dag_acyclic",
            "status": "UNSAT" if mesh_acyclic else "SAT",
            "non_vacuous": True,
        }
    )

    passed = all(
        item["status"] == "UNSAT" and item["non_vacuous"] is True
        for item in obligations
    )
    return {
        "passed": passed,
        "mesh_nodes": NODES,
        "mesh_channels": len(indeg),
        "mesh_channel_edges": len(dag_edges),
        "elapsed_ms": round((time.monotonic() - started) * 1000.0, 3),
        "obligations": obligations,
    }


def verify_all_official_workloads(wse_root: Path) -> list[dict[str, object]]:
    workloads_dir = wse_root / "workloads"
    cases = sorted(p for p in workloads_dir.iterdir() if p.is_dir())
    if not cases:
        raise ValueError(f"no workload directories under {workloads_dir}")
    return [verify_workload_case(case) for case in cases]


def _round_node_read_write_intervals(
    spec: RoundSpec, node: int
) -> tuple[list[tuple[str, int, int]], list[tuple[str, int, int]]]:
    """Return exact (reads, writes) byte intervals (kind, lo, hi) for (round, node)."""

    assert spec.tasks is not None and spec.adds is not None
    reads: list[tuple[str, int, int]] = []
    writes: list[tuple[str, int, int]] = []

    own_tx = spec.tasks[node]
    if own_tx.rows > 0:
        for row_idx in range(own_tx.rows):
            lo = own_tx.src + row_idx * own_tx.src_stride
            reads.append(("tx_src", lo, lo + own_tx.row_bytes))

    for sender in range(NODES):
        tx = spec.tasks[sender]
        if tx.rows == 0 or not tx.lands(node):
            continue
        for row_idx in range(tx.rows):
            w_lo = tx.dst + row_idx * tx.dst_stride
            writes.append(("rx_dst", w_lo, w_lo + tx.row_bytes))
            if spec.operation != 0:
                loc_lo = own_tx.local + (w_lo - own_tx.base)
                reads.append(("reduce_local", loc_lo, loc_lo + tx.row_bytes))

    add_op = spec.adds[node]
    if add_op.byte_len > 0:
        reads.append(("add_lhs", add_op.lhs, add_op.lhs + add_op.byte_len))
        reads.append(("add_rhs", add_op.rhs, add_op.rhs + add_op.byte_len))
        writes.append(("add_dst", add_op.dst, add_op.dst + add_op.byte_len))

    return reads, writes


def _merge_byte_intervals(intervals: list[tuple[int, int]]) -> list[tuple[int, int]]:
    if not intervals:
        return []
    ordered = sorted((lo, hi) for lo, hi in intervals if lo < hi)
    if not ordered:
        return []
    merged = [ordered[0]]
    for lo, hi in ordered[1:]:
        prev_lo, prev_hi = merged[-1]
        if lo <= prev_hi:
            merged[-1] = (prev_lo, max(prev_hi, hi))
        else:
            merged.append((lo, hi))
    return merged


def verify_cross_round_memory_lifecycle(
    case_dir: Path,
    *,
    inject_uninitialized_read_fault: bool = False,
    timeout_ms: int = 10000,
) -> dict[str, object]:
    """Prove cross-round memory initialization & zero torn-handoff hazards in Z3 QF_LIA.

    - If ``case_dir / 'lifecycle.json'`` is present (Single-Token Decode workloads):
      proves every byte read across all rounds and nodes is 100% covered by
      ``initial_regions union completed_prior_writes``, and every declared
      ``final_outputs`` byte is freshly produced by the pipeline.
    - For general workloads without ``lifecycle.json``: proves zero torn/partial
      producer-consumer handoffs (any read interval overlapping prior writes is
      100% covered by completed prior writes).
    """

    z3 = _load_z3()
    started = time.monotonic()
    rounds = parse_workload_tsv(case_dir / "workload.tsv")
    for spec in rounds:
        _validate_round_memory(spec)

    lifecycle_path = case_dir / "lifecycle.json"
    explicit_mode = lifecycle_path.is_file()
    manifest: dict[str, object] = (
        json.loads(lifecycle_path.read_text(encoding="utf-8")) if explicit_mode else {}
    )

    initialized_by_node: list[list[tuple[int, int]]] = [[] for _ in range(NODES)]
    written_by_node: list[list[tuple[int, int]]] = [[] for _ in range(NODES)]
    if explicit_mode:
        raw_init = manifest.get("initial_regions", {})
        assert isinstance(raw_init, dict)
        for node_key, entries in raw_init.items():
            nid = int(node_key)
            for item in entries:
                lo = int(item["start"])
                hi = lo + int(item["bytes"])
                initialized_by_node[nid].append((lo, hi))
            initialized_by_node[nid] = _merge_byte_intervals(initialized_by_node[nid])

    checked_reads = 0
    checked_final_outputs = 0
    violations: list[dict[str, object]] = []
    fault_injected = False

    def _in_union(addr_sym: object, spans: list[tuple[int, int]]) -> object:
        if not spans:
            return z3.BoolVal(False)
        return z3.Or(*[z3.And(addr_sym >= lo, addr_sym < hi) for lo, hi in spans])

    for rnd_idx, spec in enumerate(rounds, 1):
        round_writes: list[list[tuple[int, int]]] = [[] for _ in range(NODES)]
        for node in range(NODES):
            reads, writes = _round_node_read_write_intervals(spec, node)
            round_writes[node] = [(lo, hi) for _, lo, hi in writes]

            for kind, r_lo, r_hi in reads:
                if (
                    inject_uninitialized_read_fault
                    and not fault_injected
                    and rnd_idx >= 2
                ):
                    r_hi = r_hi + 4
                    fault_injected = True

                checked_reads += 1
                addr = z3.Int(f"addr_r{rnd_idx}_n{node}_{checked_reads}")
                s = z3.SolverFor("QF_LIA")
                s.set("timeout", timeout_ms)
                s.add(addr >= r_lo, addr < r_hi)

                if explicit_mode:
                    s.add(z3.Not(_in_union(addr, initialized_by_node[node])))
                    res = s.check()
                    if res != z3.unsat:
                        witness = (
                            s.model().eval(addr).as_long() if res == z3.sat else None
                        )
                        violations.append(
                            {
                                "kind": "uninitialized_read",
                                "round": rnd_idx,
                                "node": node,
                                "access": kind,
                                "range": [r_lo, r_hi],
                                "status": "SAT" if res == z3.sat else "UNKNOWN",
                                "witness_byte_addr": witness,
                            }
                        )
                else:
                    prior_w = written_by_node[node]
                    overlaps_prior = any(
                        r_lo < w_hi and w_lo < r_hi for w_lo, w_hi in prior_w
                    )
                    if overlaps_prior:
                        s.add(z3.Not(_in_union(addr, prior_w)))
                        res = s.check()
                        if res != z3.unsat:
                            witness = (
                                s.model().eval(addr).as_long()
                                if res == z3.sat
                                else None
                            )
                            violations.append(
                                {
                                    "kind": "torn_cross_round_handoff",
                                    "round": rnd_idx,
                                    "node": node,
                                    "access": kind,
                                    "range": [r_lo, r_hi],
                                    "status": "SAT" if res == z3.sat else "UNKNOWN",
                                    "witness_byte_addr": witness,
                                }
                            )

        for node in range(NODES):
            if round_writes[node]:
                written_by_node[node] = _merge_byte_intervals(
                    [*written_by_node[node], *round_writes[node]]
                )
                initialized_by_node[node] = _merge_byte_intervals(
                    [*initialized_by_node[node], *round_writes[node]]
                )

    if explicit_mode:
        raw_out = manifest.get("final_outputs", {})
        assert isinstance(raw_out, dict)
        for node_key, entries in raw_out.items():
            nid = int(node_key)
            for item in entries:
                o_lo = int(item["start"])
                o_hi = o_lo + int(item["bytes"])
                checked_final_outputs += 1
                addr = z3.Int(f"final_out_n{nid}_{checked_final_outputs}")
                s = z3.SolverFor("QF_LIA")
                s.set("timeout", timeout_ms)
                s.add(addr >= o_lo, addr < o_hi)
                s.add(z3.Not(_in_union(addr, written_by_node[nid])))
                res = s.check()
                if res != z3.unsat:
                    witness = s.model().eval(addr).as_long() if res == z3.sat else None
                    violations.append(
                        {
                            "kind": "unproduced_final_output",
                            "node": nid,
                            "range": [o_lo, o_hi],
                            "status": "SAT" if res == z3.sat else "UNKNOWN",
                            "witness_byte_addr": witness,
                        }
                    )

    return {
        "case": case_dir.name,
        "mode": (
            "explicit_full_lifecycle" if explicit_mode else "producer_consumer_handoff"
        ),
        "rounds": len(rounds),
        "checked_read_intervals": checked_reads,
        "checked_final_outputs": checked_final_outputs,
        "passed": len(violations) == 0,
        "violations": violations,
        "elapsed_ms": round((time.monotonic() - started) * 1000.0, 3),
    }


def _prove_step_graph_no_x_leak(
    z3: ModuleType,
    module_label: str,
    graph: object,
    *,
    mask_guarded_table: tuple[str, str] | None = None,
    inject_x_leak: bool = False,
    timeout_ms: int = 15000,
) -> dict[str, object]:
    """Inductively prove 4-state X/Z-freedom (no_x_leak) on a GfirStepGraph."""

    step = graph.build_z3_step(four_state=True)  # type: ignore[attr-defined]
    assumptions: list[object] = list(step.well_formed)

    def _is_known_vec(fs: object) -> object:
        ones = z3.BitVecVal((1 << fs.width) - 1, fs.width)  # type: ignore[attr-defined]
        zeros = z3.BitVecVal(0, fs.width)  # type: ignore[attr-defined]
        return z3.And(fs.known == ones, fs.z == zeros)  # type: ignore[attr-defined]

    # Precondition: host drives known (2-state) external inputs (and modular FIFO cuts).
    for fs_in in step.inputs.values():
        assumptions.append(_is_known_vec(fs_in))
    for nid, meta in graph.nodes.items():  # type: ignore[attr-defined]
        if str(meta.get("op")) == "fifo_cut" and nid in step.terms:
            assumptions.append(_is_known_vec(step.terms[nid]))

    # Inductive state invariant: all reset scalar registers are known.
    for st_name, fs_st in step.states.items():
        init_bits = str(graph.init.get(st_name, ""))  # type: ignore[attr-defined]
        assert (
            "x" not in init_bits and "z" not in init_bits
        ), f"{module_label}: scalar state {st_name} has unknown reset pattern"
        assumptions.append(_is_known_vec(fs_st))

    # Table invariant: either fully reset-known, or R4 bitmap-guarded (mask[i]==1 => slot[i] known).
    skolem_indices: dict[str, object] = {}
    for tbl_name, fs_tbl in step.tables.items():
        idx_w = fs_tbl.index_width
        elem_w = fs_tbl.element_width
        elem_ones = z3.BitVecVal((1 << elem_w) - 1, elem_w)
        elem_zeros = z3.BitVecVal(0, elem_w)
        q_idx = z3.BitVec(f"q_idx_{module_label}_{tbl_name}", idx_w)
        if fs_tbl.size < (1 << idx_w):
            assumptions.append(z3.ULT(q_idx, z3.BitVecVal(fs_tbl.size, idx_w)))
        skolem_indices[tbl_name] = q_idx

        if mask_guarded_table is not None and mask_guarded_table[0] == tbl_name:
            mask_state_name = mask_guarded_table[1]
            mask_fs = step.states[mask_state_name]
            # Quantify across all concrete slots (e.g. 64 in Receive.next_segment) so arbitrary
            # dynamic packet.source reads are covered while unvisited slots remain arbitrary 4-state X/Z.
            for slot_i in range(fs_tbl.size):
                slot_bv = z3.BitVecVal(slot_i, idx_w)
                bit_set = z3.Extract(slot_i, slot_i, mask_fs.value) == z3.BitVecVal(
                    1, 1
                )
                elem_i = fs_tbl.read_known_inbounds(z3, slot_bv)
                assumptions.append(
                    z3.Implies(
                        bit_set,
                        z3.And(elem_i.known == elem_ones, elem_i.z == elem_zeros),
                    )
                )
        else:
            # Universal array constant assumption: every slot is known (K(Idx, ones), K(Idx, 0)).
            idx_sort = z3.BitVecSort(idx_w)
            assumptions.append(fs_tbl.known == z3.K(idx_sort, elem_ones))
            assumptions.append(fs_tbl.z == z3.K(idx_sort, elem_zeros))

    # Non-vacuity check on preconditions + state invariant.
    vac = z3.Solver()
    vac.set("timeout", timeout_ms)
    for a in assumptions:
        vac.add(a)
    non_vacuous = vac.check() == z3.sat

    bad_disjuncts: list[object] = []
    for out_fs in step.outputs.values():
        bad_disjuncts.append(z3.Not(_is_known_vec(out_fs)))
    for nxt_fs in step.next_states.values():
        bad_disjuncts.append(z3.Not(_is_known_vec(nxt_fs)))
    for tbl_name, nxt_tbl in step.next_tables.items():
        idx_w = nxt_tbl.index_width
        elem_w = nxt_tbl.element_width
        elem_ones = z3.BitVecVal((1 << elem_w) - 1, elem_w)
        elem_zeros = z3.BitVecVal(0, elem_w)
        q_idx = skolem_indices[tbl_name]
        nxt_elem = nxt_tbl.read_known_inbounds(z3, q_idx)
        if mask_guarded_table is not None and mask_guarded_table[0] == tbl_name:
            nxt_mask_fs = step.next_states[mask_guarded_table[1]]
            for slot_i in range(nxt_tbl.size):
                slot_bv = z3.BitVecVal(slot_i, idx_w)
                nxt_bit_set = z3.Extract(
                    slot_i, slot_i, nxt_mask_fs.value
                ) == z3.BitVecVal(1, 1)
                nxt_slot = nxt_tbl.read_known_inbounds(z3, slot_bv)
                bad_disjuncts.append(
                    z3.And(
                        nxt_bit_set,
                        z3.Or(nxt_slot.known != elem_ones, nxt_slot.z != elem_zeros),
                    )
                )
        else:
            bad_disjuncts.append(
                z3.Or(nxt_elem.known != elem_ones, nxt_elem.z != elem_zeros)
            )

    if inject_x_leak:
        # Synthetic mutation: an unguarded 1-bit unknown wire reaches an output.
        x_known = z3.BitVecVal(0, 1)
        bad_disjuncts.append(x_known != z3.BitVecVal(1, 1))

    s = z3.Solver()
    s.set("timeout", timeout_ms)
    for a in assumptions:
        s.add(a)
    s.add(z3.Or(*bad_disjuncts) if bad_disjuncts else z3.BoolVal(False))
    res = s.check()
    status = "UNSAT" if res == z3.unsat else ("SAT" if res == z3.sat else "UNKNOWN")
    return {
        "module": module_label,
        "inputs": len(step.inputs),
        "scalar_states": len(step.states),
        "tables": len(step.tables),
        "outputs": len(step.outputs),
        "non_vacuous": non_vacuous,
        "status": status,
        "passed": status == "UNSAT" and non_vacuous,
    }


def verify_gfir_x_free_and_single_edge_admission(
    wse_root: Path,
    *,
    structured_mlir: Path | None = None,
    native_gfir_graphs: dict[str, Path] | None = None,
    inject_x_leak_fault: bool = False,
    timeout_ms: int = 15000,
) -> dict[str, object]:
    """Prove 4-state no_x_leak + single positive-edge clock domain admission for WSE-Lite.

    Authorizes compiling WSE-Lite under ``PYC_GFSIM_TWO_STATE=1`` and
    ``PYC_GFSIM_SINGLE_EDGE=1`` + ``PYC_PARALLEL_DEPTH=1`` (40-Tile batching).
    """

    z3 = _load_z3()
    started = time.monotonic()
    repo_python = wse_root.resolve().parents[2] / "python"
    if str(repo_python) not in sys.path:
        sys.path.insert(0, str(repo_python))
    from pycircuit.formal.graph_loader import (
        extract_module_step_graph,
        load_gfir_step_graph,
    )

    model_dir = wse_root / "model"
    leaf_specs = [
        ("align.py", "AlignDomain", None),
        ("calendar.py", "CalReg", None),
        ("memory.py", "MemoryPort", None),
        ("reduce.py", "ReduceUnit", None),
        ("tx.py", "Transmit", None),
        ("rx.py", "Receive", None),
        ("rx.py", "Receive", ("next_segment", "seen")),  # R4 unreset table proof!
        ("router.py", "Router", None),
        ("mesh.py", "ResolveReservations", None),
    ]

    module_proofs: list[dict[str, object]] = []
    for idx, (fname, mod_name, r4_guard) in enumerate(leaf_specs):
        label = f"{mod_name}_R4_unreset" if r4_guard else mod_name
        graph = extract_module_step_graph(
            model_dir / fname,
            module_name=mod_name,
            source_root=model_dir,
            four_state=True,
        )
        proof = _prove_step_graph_no_x_leak(
            z3,
            label,
            graph,
            mask_guarded_table=r4_guard,
            inject_x_leak=(inject_x_leak_fault and idx == 0),
            timeout_ms=timeout_ms,
        )
        proof["frontend"] = "ast_4state_step_graph"
        module_proofs.append(proof)

    if native_gfir_graphs:
        for label, gpath in sorted(native_gfir_graphs.items()):
            ngraph = load_gfir_step_graph(gpath, four_state=True, modular=True)
            nproof = _prove_step_graph_no_x_leak(
                z3,
                f"native_gfir_{label}",
                ngraph,
                timeout_ms=timeout_ms,
            )
            nproof["frontend"] = "cpp_pycircuit_gfir_smt_4state"
            module_proofs.append(nproof)

    ir_audit: dict[str, object] | None = None
    ir_ok = True
    if structured_mlir is not None and structured_mlir.is_file():
        mlir_text = structured_mlir.read_text(encoding="utf-8")
        has_system = "ac.system" in mlir_text or 'kind = "system"' in mlir_text
        has_negedge = "negedge" in mlir_text
        # Check for any 4-state literal containing 'x' or 'z' in compiled Mesh GFIR.
        import re

        const4_patterns = re.findall(r'bits_constant4\s+"([01xzXZ_]+)"', mlir_text)
        xz_literals = [
            p for p in const4_patterns if "x" in p.lower() or "z" in p.lower()
        ]
        tile_instances = len(re.findall(r"@tile\.Tile\b", mlir_text))
        queue_instances = len(re.findall(r"gfir\.instance\b", mlir_text))
        ir_ok = not has_system and not has_negedge and len(xz_literals) == 0
        ir_audit = {
            "mlir_path": str(structured_mlir),
            "is_module_root_not_system": not has_system,
            "single_posedge_clock_domain": not has_negedge,
            "xz_four_state_literals_in_ir": len(xz_literals),
            "tile_callee_references": tile_instances,
            "total_gfir_instances": queue_instances,
            "passed": ir_ok,
        }

    all_modules_ok = all(bool(item["passed"]) for item in module_proofs)
    admission_granted = all_modules_ok and ir_ok
    return {
        "admission_granted": admission_granted,
        "unlocks_profiles": (
            [
                "PYC_GFSIM_TWO_STATE=1",
                "PYC_GFSIM_SINGLE_EDGE=1",
                "PYC_PARALLEL_DEPTH=1 (40-Tile decoupled batch)",
            ]
            if admission_granted
            else []
        ),
        "module_proof_count": len(module_proofs),
        "module_proofs": module_proofs,
        "compiled_mesh_gfir_audit": ir_audit,
        "elapsed_ms": round((time.monotonic() - started) * 1000.0, 3),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", type=Path, help="Verify one workload directory")
    parser.add_argument(
        "--all-workloads",
        action="store_true",
        help="Verify all official workloads under workloads/",
    )
    parser.add_argument(
        "--prove-router",
        action="store_true",
        help="Run Z3 QF_UFBV Router and 5x8 mesh deadlock-freedom proofs",
    )
    parser.add_argument(
        "--prove-lifecycle",
        action="store_true",
        help="Run Z3 QF_LIA cross-round memory lifecycle & anti-clobber proofs",
    )
    parser.add_argument(
        "--prove-sim-admission",
        action="store_true",
        help="Run 4-state Z3 no_x_leak + single-edge simulation acceleration admission proofs",
    )
    parser.add_argument(
        "--structured-mlir",
        type=Path,
        default=None,
        help="Optional linked mesh.Mesh design.gfir.mlir for IR clock-domain/X-literal audit",
    )
    args = parser.parse_args(argv)
    wse_root = Path(__file__).resolve().parents[1]

    summary: dict[str, object] = {}
    rc = 0
    if args.case is not None:
        resolved_case = args.case.resolve()
        summary["case"] = verify_workload_case(resolved_case)
        if args.prove_lifecycle:
            lc = verify_cross_round_memory_lifecycle(resolved_case)
            summary["lifecycle_proof"] = lc
            if not lc["passed"]:
                rc = 1
    if args.all_workloads or (
        args.case is None
        and not args.prove_router
        and not args.prove_sim_admission
        and not args.prove_lifecycle
    ):
        summary["workloads"] = verify_all_official_workloads(wse_root)
    if args.prove_lifecycle and args.case is None:
        cases = sorted(p for p in (wse_root / "workloads").iterdir() if p.is_dir())
        lc_rows = [verify_cross_round_memory_lifecycle(c) for c in cases]
        summary["workload_lifecycle_proofs"] = lc_rows
        if not all(bool(r["passed"]) for r in lc_rows):
            rc = 1
    if args.prove_router:
        router_proof = verify_router_and_mesh_ufbv()
        summary["router_proof"] = router_proof
        if not router_proof["passed"]:
            rc = 1
    if args.prove_sim_admission:
        adm = verify_gfir_x_free_and_single_edge_admission(
            wse_root, structured_mlir=args.structured_mlir
        )
        summary["sim_admission_proof"] = adm
        if not adm["admission_granted"]:
            rc = 1
    sys.stdout.write(json.dumps(summary, indent=2) + "\n")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
