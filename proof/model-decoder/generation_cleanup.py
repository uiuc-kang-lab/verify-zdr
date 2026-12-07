#!/usr/bin/env python3
"""Compose the linked generation cleanup, decoder reset and zero fills to RET."""

import argparse
import hashlib
import json
import struct
import tempfile
from dataclasses import dataclass
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration, source_dimensions
from check_large_zero import product_sizes, solve
import generation_emission as emission
from generation_zero import all_lengths
from transition import bv
from kv_lifetime_machine import (
    A,
    MEMSET,
    RESET,
    Machine,
    Opaque,
    decoded,
    register,
    require,
)
from kv_lifetime_owner import reset

GENERATE = 0xB0DD10
CLEAR = 0xB0DE10
PRESERVE = 0xB0DE20
RET = 0xB0DE58
# Coordinates used in #118, where the preceding Decoder::step entered at F.
F = 8576
OLD_SUFFIX = (296, 8464)


@dataclass(frozen=True)
class Extent:
    """An arbitrary element count scaled by an exact nonwrapping power of two."""

    name: str
    scale: int = 1

    def __lshift__(self, shift):
        return Extent(self.name, self.scale << shift)

    def smt(self):
        return f"(* {self.scale} {self.name})"


class Caller(Machine):
    def __init__(self):
        super().__init__({"stack": (F - 32, F + 160), "decoder": (0, 69736)})
        self.events = []

    def write(self, p, size, value):
        super().write(p, size, value)
        self.events.append((p, size, value))

    def zero(self, pc):
        dest, byte, count = [self.value(f"x{i}") for i in range(3)]
        require(
            byte == 0
            and dest in (A("out"), A("logits"), A("cache"), A("decoder", 104)),
            "unexpected memset destination or fill value",
        )
        self.events.append((dest, count, 0))
        target = self.value("x30")
        self.abi_return(pc)
        self.put("x0", dest)
        self.put("x30", target)
        return target


def caller(raw, reset_raw, clear, logits_empty):
    code = decoded(raw, GENERATE) | decoded(reset_raw, RESET)
    s = Caller()
    s.put("sp", A("stack", F + 160))
    saved = s.x.copy()
    s.go(code, GENERATE, GENERATE + 32)
    require(s.value("sp") == A("stack", F), "saved frame base")
    # Intervening code can change every live GPR and the local variables. Supply
    # exactly its preserved callee-save slots and the actual cleanup arguments.
    for i in range(31):
        s.put(f"x{i}", Opaque(f"cut x{i}"))
    s.put("x21", A("decoder"))
    s.put("x20", 0 if logits_empty else Extent("logit_words"))
    if not logits_empty:
        s.put("x19", A("logits"))
        s.put("x22", Extent("logit_words", 4))
    if clear:
        s.put("x24", A("out"))
        s.put("x26", Extent("output_words", 4))
    s.cells[A("decoder", 64), 8] = A("cache")
    s.cells[A("decoder", 72), 8] = Extent("capacity", 57344)
    s.events.clear()
    calls = []
    visited = set()
    pc = CLEAR if clear else PRESERVE
    while pc != saved["x30"]:
        require(pc in code and pc not in visited, f"unexpected cleanup transfer {pc}")
        visited.add(pc)
        ins = code[pc]
        if ins.mnemonic in ("bl", "b") and ins.operands[0].imm in (RESET, MEMSET):
            target = ins.operands[0].imm
            if ins.mnemonic == "bl":
                s.put("x30", pc + 4)
            calls.append((pc, target))
            if target == MEMSET:
                pc = s.zero(pc)
            else:
                require(s.value("x0") == A("decoder"), "wrong reset receiver")
                pc = target
        elif ins.mnemonic in ("cbz", "cbnz"):
            x = s.value(register(ins, ins.operands[0]))
            if pc == RESET + 20:
                require(x == Extent("capacity", 57344), "reset cache count guard")
                is_zero = False  # constructor capacity is in 1..2048
            else:
                require(
                    x == (0 if logits_empty else Extent("logit_words")),
                    "wrong logits-empty guard",
                )
                is_zero = logits_empty
            pc = ins.operands[1].imm if is_zero == (ins.mnemonic == "cbz") else pc + 4
        else:
            pc = s.instruction(ins)
    require(RET in visited and code[RET].mnemonic == "ret", "original caller RET")
    require(
        all(s.x[k] == saved[k] for k in ["sp", *(f"x{i}" for i in range(19, 31))]),
        "original caller save bank",
    )
    expect = (
        ([(CLEAR + 12, MEMSET)] if clear else [])
        + [(PRESERVE + 4, RESET), (RESET + 36, MEMSET), (RESET + 80, MEMSET)]
        + ([] if logits_empty else [(PRESERVE + 24, MEMSET)])
    )
    require(calls == expect, "wrong native cleanup call schedule")
    return s.events, visited


def checked_bytes(events, clear, logits_empty, solver):
    # For a single arbitrary byte of memory in any separated region, apply all
    # decoded stores in execution order. Its pre-value is unconstrained.
    names = ["stack", "decoder", "out", "cache", "logits", "result", "other"]

    def within(p, size):
        lo = p.offset
        z = size.smt() if isinstance(size, Extent) else size
        return (
            f"(and (= region {names.index(p.region)}) (<= {lo} a) (< a (+ {lo} {z})))"
        )

    scratch = within(A("stack", F - 32), 24)
    before = "old"
    for i, (p, size, val) in enumerate(events):
        if p.region == "stack":
            require(
                isinstance(size, int)
                and F - 32 <= p.offset
                and p.offset + size <= F - 8,
                "unexpected caller stack store",
            )
            byte = f"(spill {i} a)"
        else:
            require(
                val in (0, 1) and (val == 0 or size == 1),
                "unexpected cleanup byte value",
            )
            byte = str(val)
        before = f"(ite {within(p, size)} {byte} {before})"
    zeroes = [
        within(A("cache"), Extent("capacity", 229376)),
        within(A("decoder", 104), 69632),
    ]
    zeroes.extend(within(A("decoder", i), 8) for i in (40, 48, 80))
    if clear:
        zeroes.append(within(A("out"), Extent("output_words", 4)))
    zeroes.append(within(A("logits"), Extent("logit_words", 4)))
    want = f"(ite {within(A('decoder', 88), 1)} 1 (ite (or {' '.join(zeroes)}) 0 old))"
    retired = within(A("stack", OLD_SUFFIX[0]), OLD_SUFFIX[1] - OLD_SUFFIX[0])
    query = f"""(set-logic QF_UFLIA)
(declare-const a Int)(declare-const region Int)(declare-const old Int)(declare-fun spill (Int Int) Int)
(declare-const capacity Int)(declare-const output_words Int)(declare-const logit_words Int)
(assert (and (<= 1 capacity 2048) (<= 0 output_words) (<= 0 logit_words)
             (< (* 4 output_words) {1 << 64}) (< (* 4 logit_words) {1 << 64})
             {"(= logit_words 0)" if logits_empty else "(> logit_words 0)"}))
(define-fun actual () Int {before})
(check-sat)
(push)(assert (and (not {scratch}) (distinct actual {want})))(check-sat)(pop)
(push)(assert (and {retired} (distinct actual old)))(check-sat)(pop)
"""
    require(
        solve(solver, query) == ["sat", "unsat", "unsat"], "cleanup byte postcondition"
    )


def emission_handoff(raw, solver):
    # Replay the established selector-return proof and check every terminal
    # successor has these cleanup arguments and preserves the saved stack.
    claims, feasible = emission.queries(raw, solver)
    require(set(claims.values()) == {"unsat"}, "generation emission proof")
    _, paths = emission.paths(raw)
    stop_count = 0
    for i, path in enumerate(paths):
        if path.pc == emission.HEADER or feasible[f"branch_{i}"] == "unsat":
            continue
        require(path.pc in (CLEAR, PRESERVE), "emission cleanup entry")
        expected = {
            "x19": "logits",
            "x20": bv(151936),
            "x21": "owner",
            "x22": bv(607744),
        }
        if path.pc == CLEAR:
            # X26 is the incoming output byte extent, including across the
            # normal ABI returns from Decoder::step and cancellation polling.
            expected.update(x24="out", x26="x26")
        require(
            all(path.registers[k] == v for k, v in expected.items()),
            "emission cleanup argument",
        )
        require(
            all(where[0] == "result" for where, _, _ in path.stores),
            "emission overwrote save bank",
        )
        stop_count += 1
    require(stop_count == 6, "missing feasible terminal emission paths")
    return stop_count


def layout():
    return {
        "generate": json.loads((HERE / "first-max-layout.json").read_text())[
            "generate"
        ],
        "decoder_reset": json.loads((HERE / "kv-lifetime-layout.json").read_text())[
            "decoder_reset"
        ],
        "memset": json.loads(integration.LAYOUT.read_text())["memset"],
    }


def mutations(raw, solver):
    def changed(name, base, addr, word):
        buf = bytearray(raw[name])
        struct.pack_into("<I", buf, addr - base, word)
        return buf

    # A substantive failure of the exact postcondition, guard, ABI or native
    # footprint is required; unrelated parse failures cannot satisfy a control.
    cases = [
        (
            "clear-one-word",
            "generate",
            GENERATE,
            CLEAR + 8,
            0xD2800082,
            "cleanup byte postcondition",
        ),
        (
            "clear-wrong-logits-count",
            "generate",
            GENERATE,
            PRESERVE + 20,
            0xAA1403E2,
            "cleanup byte postcondition",
        ),
        (
            "skip-nonempty-logits",
            "generate",
            GENERATE,
            PRESERVE + 8,
            0xB50000B4,
            "wrong native cleanup call schedule",
        ),
        (
            "lose-return-register",
            "generate",
            GENERATE,
            PRESERVE + 28,
            0xA9484FF4,
            "original caller save bank",
        ),
        (
            "wrong-reset-cache-count",
            "decoder_reset",
            RESET,
            RESET + 28,
            0xD37FF902,
            "cleanup byte postcondition",
        ),
        (
            "short-omit-last-bytes",
            "memset",
            MEMSET,
            MEMSET + 92,
            0x3C9E0080,
            "short zero byte coverage",
        ),
        (
            "misaligned-large-tail",
            "memset",
            MEMSET,
            MEMSET + 252,
            0xAD3E8080,
            "simd_below_160: tail",
        ),
    ]
    rejected = []
    for title, name, base, addr, word, message in cases:
        data = dict(raw)
        data[name] = changed(name, base, addr, word)
        try:
            if name == "memset":
                all_lengths(data[name], solver)
            else:
                events, _ = caller(data["generate"], data["decoder_reset"], True, False)
                checked_bytes(events, True, False, solver)
        except ValueError as exc:
            if message not in str(exc):
                raise ValueError(f"{title}: wrong failure ({exc})") from exc
        else:
            raise ValueError(f"accepted cleanup mutation {title}")
        rejected.append(title)
    return rejected


def run(elf, solver, negative):
    source_dimensions()
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(h in IMAGES, "unknown service ELF")
    entries = layout()
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        integration.bind_code(elf, root, h, entries)
        raw = {name: (root / (name + ".bin")).read_bytes() for name in entries}
    require(product_sizes(solver), "reset shape")
    stops = emission_handoff(raw["generate"], solver)
    leaf = all_lengths(raw["memset"], solver)
    owner = reset(raw["decoder_reset"])
    routes = {}
    instructions = decoded(raw["generate"], GENERATE) | decoded(
        raw["decoder_reset"], RESET
    )
    reached = set(range(GENERATE, GENERATE + 32, 4))
    for clear in (False, True):
        for empty in (False, True):
            events, pcs = caller(raw["generate"], raw["decoder_reset"], clear, empty)
            checked_bytes(events, clear, empty, solver)
            reached.update(pcs)
            routes[
                f"{'clear' if clear else 'keep'}_{'empty' if empty else 'nonempty'}_logits"
            ] = len(pcs)
    # X18 is the platform register; the low 64 bits of V8..V15 are
    # nonvolatile under AAPCS64. No instruction even writes their full vectors.
    platform = {"x18", "w18"} | {
        f"{prefix}{i}" for i in range(8, 16) for prefix in "vqbhsd"
    }
    touched = [instructions[pc] for pc in reached] + list(
        decoded(raw["memset"], MEMSET).values()
    )
    require(
        all(
            not ({ins.reg_name(reg) for reg in ins.regs_access()[1]} & platform)
            for ins in touched
        ),
        "platform or SIMD register clobber",
    )
    return {
        "elf_sha256": h,
        "symbol_sha256": {k: v["sha256"] for k, v in entries.items()},
        "solver_sha256": hashlib.sha256(solver.read_bytes()).hexdigest(),
        "routes_instructions_excluding_memset": routes,
        "memset": leaf,
        "decoder_reset": owner,
        "emission_terminal_handoffs": stops,
        "original_caller_sp_restored_bytes": 160,
        "preserved_saved_registers": "X19..X30, X18, V8..V15",
        "previous_decoder_stack_suffix_bytes": 8168,
        "controls": mutations(raw, solver) if negative else [],
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
