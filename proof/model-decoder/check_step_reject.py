#!/usr/bin/env python3
"""Prove the three original normal early-rejection returns of Decoder::step."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_ffn import patch
from check_norm_call import VOCAB, both, declared
from logit_return import RET, require
from norm_call_path import STEP, Address, Trace, equal, term
from output_projection import discharge

ACCEPT = 0xB3DD70
CASES = {
    "token": ([False], 3),
    "output": ([True, True], 4),
    "context": ([True, False, True], 2),
    "admitted": ([True, False, False], None),
}
SAVES = tuple(range(8480, 8576, 8))


class Entry(Trace):
    def compare(self, a, b):
        super().compare(a, b)
        self.last_compare = (a, b)


def guards():
    valid = f"(bvult token {term(VOCAB)})"
    shape = equal("loglen", VOCAB)
    room = "(bvult pos cap)"
    return {
        "token": f"(not {valid})",
        "output": both(valid, f"(not {shape})"),
        "context": both(valid, shape, f"(not {room})"),
        "admitted": both(valid, shape, room),
    }


def path(code, name, solver):
    choices, status = CASES[name]
    s = Entry()
    original = list(s.regs)
    s.execute(code, choices, {RET, ACCEPT})
    goal = {
        "guard_equivalence": equal(both(*s.path), guards()[name]),
        "exact_endpoint": str(
            s.pc == (RET if status is not None else ACCEPT) and not s.calls
        ).lower(),
    }
    if status is None:
        return discharge(declared(), [], goal, solver), s
    ret = struct.unpack_from("<I", code, RET - STEP)[0]
    require(ret & 0xFFFFFC1F == 0xD65F0000, "unsupported epilogue transfer")
    target = s.read((ret >> 5) & 31)
    owner = name == "context"
    registers = list(original)
    registers[0] = status
    registers[8:10] = ["cap", "pos"] if owner else [VOCAB - 1, VOCAB]
    wanted_flags = {
        "token": ("token", VOCAB - 1),
        "output": ("loglen", VOCAB),
        "context": ("pos", "cap"),
    }[name]
    objreads = [a.offset for a in s.reads if a.region == "obj"]
    others = [a.offset for a in s.reads if a.region == "stack"]
    writes = [a.offset for a in s.stores if a.region == "stack"]
    expected_saves = [29, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19]
    goal.update(
        {
            "error_tag": equal(s.regs[0], status),
            "all_x1_x30": both(
                *(equal(a, b) for a, b in zip(s.regs[1:], registers[1:], strict=True))
            ),
            "incoming_link": equal(target, original[30]),
            "original_sp": equal(s.sp, Address("stack", 8576)),
            "last_nzcv_comparison": both(
                *(
                    equal(a, b)
                    for a, b in zip(s.last_compare, wanted_flags, strict=True)
                )
            ),
            "all_stores": str(
                len(writes) == len(s.stores)
                and sorted(writes) == sorted([*SAVES, *([88, 128] if owner else [])])
            ).lower(),
            "saved_words": both(
                *(
                    equal(s.slots[Address("stack", o)], original[r])
                    for o, r in zip(SAVES, expected_saves, strict=True)
                )
            ),
            "only_argument_reads": str(
                objreads == ([40, 96] if owner else [])
                and set(others) == {4384, 288, *SAVES}
                and len(s.reads) == len(objreads) + 14
            ).lower(),
        }
    )
    if owner:
        goal["saved_context_fields"] = both(
            equal(s.slots.get(Address("stack", 88), "x0"), Address("obj", 40)),
            equal(s.slots.get(Address("stack", 128), "x0"), "pos"),
        )
    return discharge(declared(), [], goal, solver), s


def frame(s, solver):
    # The address interpreter emitted only aligned integer stores of eight bytes.
    # For an arbitrary observed byte outside the touched stack intervals prove
    # its address avoids each actual STR/STP word in the instruction trace.
    stores = sorted({a.offset for a in s.stores})
    require(all(a.region == "stack" for a in s.stores), "non-stack write")
    decl = """(set-logic QF_AUFLIA)
(declare-const before (Array Int Int))(declare-const replacement (Array Int Int))
(declare-const sp Int)(declare-const p Int)(declare-const first Int)(declare-const size Int)
(define-fun sep ((a Int)(n Int)(b Int)(m Int)) Bool (or (<= (+ a n) b) (<= (+ b m) a)))
(assert (and (<= 0 sp) (<= (+ sp 8576) 18446744073709551616) (= (mod sp 16) 0)
(<= 0 p) (< p 18446744073709551616) (<= 0 first) (<= 0 size) (<= (+ first size) 18446744073709551616)))
"""
    away = "(and " + " ".join(f"(sep p 1 (+ sp {o}) 8)" for o in stores) + ")"
    intervals = [(8480, 96)] + ([(88, 8), (128, 8)] if len(stores) > 12 else [])
    outside = (
        "(and " + " ".join(f"(sep p 1 (+ sp {o}) {n})" for o, n in intervals) + ")"
    )
    separated = "(and (<= first p) (< p (+ first size)) (sep first size sp 8576))"
    # An arbitrary replacement byte at each STR/STP write covers every
    # possible caller-register value and every possible prior memory byte.
    mem = "before"
    for slot in s.stores:
        for j in range(8):
            at = f"(+ sp {slot.offset + j})"
            mem = f"(store {mem} {at} (select replacement {at}))"
    unchanged = f"(= (select {mem} p) (select before p))"
    return discharge(
        decl,
        [],
        {
            "same_raw_byte_outside_writes": f"(=> {outside} {unchanged})",
            "same_raw_byte_in_separate_region": f"(=> {separated} {unchanged})",
            "exact_changed_byte_footprint": f"(= {outside} {away})",
            "every_byte_of_separate_region": f"(=> {separated} {away})",
        },
        solver,
    )


def controls(code, solver):
    out = {}
    for label, pc, op, case, key in [
        ("reject_last_token", 0xB3DD3C, 0x54000063, "token", "guard_equivalence"),
        (
            "wrong_logit_word_count_comparison",
            0xB3DD48,
            0xEB08007F,
            "output",
            "guard_equivalence",
        ),
        (
            "admit_equal_full_context",
            0xB3DD6C,
            0x540001E8,
            "context",
            "guard_equivalence",
        ),
        ("return_output_for_token", 0xB3DD40, 0x52800080, "token", "error_tag"),
        ("return_token_for_output", 0xB3DDA0, 0x52800060, "output", "error_tag"),
        ("return_wrong_context_tag", 0xB3DDA8, 0x52800020, "context", "error_tag"),
        ("store_context_through_owner", 0xB3DD5C, 0xF9002E68, "context", "all_stores"),
        ("return_through_fp", RET, 0xD65F03A0, "context", "incoming_link"),
        ("swap_two_caller_registers", 0xB3F320, 0xA94553F3, "output", "all_x1_x30"),
        ("change_sp_pop_size", 0xB3F334, 0xA8C57BFD, "token", "original_sp"),
    ]:
        alt = patch(code, STEP, pc, op)
        r, _ = path(alt, case, solver)
        require(r[key] == "sat", f"survived {label} with {r[key]}")
        out[label] = f"{case}.{key}"
    return out


def run(elf, solver, negative):
    with elf.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    require(digest in IMAGES, "wrong service image")
    layout = {
        "model_step": json.loads((HERE / "embedding-layout.json").read_text())[
            "model_step"
        ]
    }
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        integration.bind_code(elf, d, digest, layout)
        code = (d / "model_step.bin").read_bytes()
    results = {}
    frames = {}
    counts = {}
    for name in CASES:
        r, s = path(code, name, solver)
        require(set(r.values()) == {"unsat"}, f"{name}: {r}")
        results[name] = r
        counts[name] = len(s.pcs) + (name != "admitted")
        if name != "admitted":
            frames[name] = frame(s, solver)
            require(
                set(frames[name].values()) == {"unsat"}, "undischarged memory frame"
            )
    return {
        "elf_sha256": digest,
        "symbol": layout["model_step"],
        "paths": results,
        "frames": frames,
        "instructions": counts,
        "entry_pc": hex(STEP),
        "admitted_pc": hex(ACCEPT),
        "ret": hex(RET),
        "semantic_instruction_controls": controls(code, solver) if negative else {},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver.resolve(), a.controls), indent=2))
