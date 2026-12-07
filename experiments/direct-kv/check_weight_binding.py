#!/usr/bin/env python3
"""Match every Verus layer-weight field to the native descriptor that actually reaches its callee."""

import argparse
import json
import re
import tempfile
from pathlib import Path

from check_numerical import HERE, ROOT, bind, require
from decoder_tail import Machine
from attention_caller import Status
from rotary_machine import profile, seed, stack
from head_path import WEIGHTS as EMBED_BYTES
from kv_lifetime_machine import decoded
from matvec_machine import add, word_at
from numerical_caller import LAYER_BYTES, WEIGHTS
from publish_proof import both, eq, field, le, lo
from check_large_zero import solve
from transition import bv


def physical_fields(article):
    expr = r"(?:b|\(b\+(\d+)\))/2"
    spans = {}
    for name, a, b in re.findall(
        r"v\.(\w+)\s*==\s*w\.subrange\(" + expr + "," + expr + r"\)", article
    ):
        require(name not in spans, "duplicate formal weight field")
        spans[name] = (int(a or 0), int(b or 0))
    require(
        len(spans) == 11
        and list(spans.values())[0][0] == 0
        and list(spans.values())[-1][1] == LAYER_BYTES,
        "incomplete Verus span table",
    )
    require(
        all(i[1] == j[0] for i, j in zip(spans.values(), list(spans.values())[1:])),
        "discontinuous Verus span",
    )
    return spans


class State(Machine, Status):
    """Keep concrete caller-stack byte offsets while carrying symbolic words."""

    def __init__(self, code, pc):
        super().__init__(code, pc)
        self.stack_values = {}

    def step(self, choices):
        self.current = self.ins[self.pc]
        self.accessed = 0
        return super().step(choices)

    def offset(self, size):
        from capstone.arm64 import ARM64_OP_MEM

        m = next(a for a in self.current.operands if a.type == ARM64_OP_MEM)
        require(
            not m.mem.index and not self.current.writeback,
            "unsupported caller indexing",
        )
        r = self.current.reg_name(m.mem.base)
        require(r in ("sp", "x19"), "unmapped physical weight field")
        k = m.mem.disp + self.accessed * size
        self.accessed += 1
        return k if r == "sp" else None

    def load(self, addr, size):
        k = self.offset(size)
        if k is not None:
            for (offset, n), v in self.stack_values.items():
                if (k, size) == (offset, n):
                    return v
                require(
                    k + size <= offset or offset + n <= k, "partial stack-word reload"
                )
        # X19 addresses only the separated owner. A fresh stack location
        # has not been modified by any earlier store in this trace.
        return self.node(word_at("mem", addr, size), size * 8)

    def store(self, addr, size, value):
        k = self.offset(size)
        require(k is not None and size == 8, "unexpected non-descriptor store")
        self.stack_values[k, size] = value


def check(raw, entries, article, solver, only=None):
    spans = physical_fields(article)
    pc = int(entries["model_step"]["pc"], 16)
    norm, mat, silu = [int(entries[k]["pc"], 16) for k in ("norm", "matvec", "silu")]
    ins = decoded(raw["model_step"], pc)
    names = ["sp", "owner", "model", "layer", *(f"x{i}" for i in range(31))]
    decl = (
        "(set-logic QF_AUFBV)\n(declare-const mem (Array (_ BitVec 64) (_ BitVec 8)))\n"
        + "".join(f"(declare-const {n} (_ BitVec 64))\n" for n in names)
    )
    slot = lambda n: add("sp", n)
    obj = lambda n: add("owner", n)
    base = add("model", add(bv(EMBED_BYTES), f"(bvmul layer {bv(LAYER_BYTES)})"))
    pre = [
        lo("layer", bv(28)),
        field("owner", 8, bv(2)),
        field(obj(8), 8, "model"),
        field(obj(16), 8, bv(WEIGHTS)),
        le("sp", slot(912)),
        le("owner", obj(69736)),
        f"(or {le(slot(912), 'owner')} {le(obj(69736), 'sp')})",
        field(slot(164), 4, bv(0, 32)),
        field(slot(168), 8, obj(32872)),
        field(slot(176), 8, obj(20584)),
        field(slot(192), 8, base),
        field(slot(200), 8, bv(2)),
    ]
    results = {}

    def args(name, s, off):
        if only and only != name:
            return
        a, b = spans[name]
        goal = both(
            eq(s.x[2 if name in ("pre", "post") else 0], slot(off)),
            eq(s.stack_values[off, 8], bv(2)),
            eq(s.stack_values[off + 8, 8], add(base, a)),
            eq(s.stack_values[off + 16, 8], bv(b - a)),
            *s.guard,
        )
        script = (
            decl
            + "\n".join(s.defs)
            + f"\n(assert {both(*pre)})(check-sat)(assert (not {goal}))(check-sat)"
        )
        ans = solve(solver, script)
        require(len(ans) == 2 and ans[0] == "sat", "infeasible span check " + name)
        results[name] = ans[1]

    def returned(s, call):
        require(
            s.pcs[-1] == pc + call and s.x[30] == bv(pc + call + 4),
            "different physical linked return",
        )
        s.pc = pc + call + 4
        # Checked callees preserve the caller's descriptor and nonvolatiles.
        s.x[:19] = [f"x{i}" for i in range(19)]
        s.guard = []
        s.pcs = []

    s = State(ins, pc + 0x1E4)
    s.x[19], s.x[22], s.x[25], s.x[27] = "owner", "layer", bv(4200), obj(8296)
    for n, dest, off, choices in [
        ("pre", norm, 0x6F4, [False, True, False]),
        ("query", mat, 0x71C, []),
        ("key", mat, 0x750, []),
        ("value", mat, 0x77C, []),
    ]:
        s.trace(dest, choices)
        args(n, s, 288)
        returned(s, off)
    s.trace(pc + 0x7A4, [])
    # The head and direct publication proofs preserve this descriptor. Rejoin
    # at the genuine attention return and verify which slice X0 denotes at BL.
    s.pc = pc + 0x130C
    s.pcs = []
    s.guard = []
    s.x[0], s.x[23] = bv(255), bv(24680)
    s.trace(mat, [False])
    args("output", s, 240)
    m = profile(entries)
    head_fields = []

    class Record(m.Heads):
        def norm_call(self, real_pc):
            fields = [self.slots[stack(264 + 8 * i), 8] for i in range(3)]
            head_fields.append((fields[0], fields[1].offset - EMBED_BYTES, fields[2]))
            return super().norm_call(real_pc)

    Record(seed(m), raw["model_step"], raw["norm"]).run()
    require(len(head_fields) == 24, "incomplete head scales")
    for name, group in [
        ("query_norm", head_fields[:16]),
        ("key_norm", head_fields[16:]),
    ]:
        if only and only != name:
            continue
        a, b = spans[name]
        results[name] = "checked" if set(group) == {(2, a, b - a)} else "mismatch"
    s = State(ins, pc + 0x1364)
    s.x[19], s.x[21], s.x[25] = "owner", bv(4200), bv(2)
    for n, dest, off, choices in [
        ("post", norm, 0x144C, [False, True]),
        ("gate", mat, 0x14A4, [False]),
        ("up", mat, 0x14CC, []),
        ("silu", silu, 0x14E0, []),
        ("down", mat, 0x1508, []),
    ]:
        s.trace(dest, choices)
        if n != "silu":
            args(n, s, 288)
        returned(s, off)
    return results


def run(elf, solver, controls):
    with tempfile.TemporaryDirectory() as tmp:
        d, e, r = bind(elf, Path(tmp))
    article = (HERE / "step_slices.rs").read_text()
    out = check(r, e, article, solver)
    require(
        len(out) == 11 and set(out.values()) == {"unsat", "checked"},
        f"disagreement in source/ELF weight map {out}",
    )
    control = {}
    if controls:
        old = "v.gate == w.subrange"
        other = "v.up == w.subrange"
        require(
            article.count(old) == article.count(other) == 1,
            "ambiguous formal selectors",
        )
        flipped = (
            article.replace(old, "v.tmp == w.subrange")
            .replace(other, old)
            .replace("v.tmp == w.subrange", other)
        )
        control = check(r, e, flipped, solver, "gate")
        require(
            control == {"gate": "sat"}, "wrong source field survived physical binding"
        )
    return {
        "elf_sha256": d,
        "verus_spans": physical_fields(article),
        "caller_agreement": out,
        "swapped_source_gate_up": control,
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
