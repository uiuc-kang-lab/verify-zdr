#!/usr/bin/env python3
"""Prove the native layer-zero K/V append and the complete attention call ABI."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_heads import run as head_proof
from check_large_zero import solve
from head_path import Address, Heads, prefix
from kv_copy import MEMCPY, execute
from kv_cuts import STEP, cuts
from matvec_machine import MEM

DECL = (
    "(set-logic QF_AUFBV)\n"
    + f"(declare-const mem {MEM})\n"
    + "".join(
        f"(declare-const {x} (_ BitVec 64))\n"
        for x in [
            "obj",
            "cache",
            "record",
            "used",
            "limit",
            "probe",
            "sp",
            "offset",
            *(f"x{i}" for i in range(31)),
        ]
    )
)


def solve_cuts(code, solver, only=None):
    out = {}
    for name, (s, pre, goals) in cuts(code).items():
        if only:
            if name != only[0]:
                continue
            goals = {only[1]: goals[only[1]]}
        sat, *values = solve(
            solver,
            DECL
            + "\n".join(s.defs)
            + f"\n(assert {pre})(check-sat)"
            + "".join(f"(push)(assert (not {p}))(check-sat)(pop)" for p in goals.values()),
        )
        if sat != "sat" or len(values) != len(goals):
            raise ValueError(f"infeasible or incomplete native cache cut {name}")
        out[name] = dict(zip(goals, values))
    return out


def induction(solver):
    # Pointers are arbitrary nonwrapping and pairwise separated allocations.
    # A quantified witness t observes an arbitrary cache byte, including bytes
    # before the request position and after the new 2,048-word record.
    setup = """(set-logic QF_LIA)
(declare-const cap Int)(declare-const pos Int)(declare-const j Int)(declare-const t Int)
(declare-const b Int)(declare-const s Int)(declare-const o Int)(declare-const c Int)
(define-fun first () Int (* pos 57344))(define-fun words () Int (* cap 57344))
(define-fun cur () Int (+ first j))(define-fun a () Int (+ c (* 4 cur)))
(define-fun published ((k Int)) Bool (and (<= (* first 4) t) (< t (* (+ first k) 4))))
(define-fun sep ((a Int)(n Int)(b Int)(m Int)) Bool (or (<= (+ a n) b) (<= (+ b m) a)))
(define-fun ok ((a Int)(n Int)) Bool (and (<= 0 a) (< (+ a n) 18446744073709551616)))
(assert (and (<= 1 cap) (<= cap 2048) (<= 0 pos) (< pos cap)
 (<= 0 j) (< j 2048) (<= 0 b) (< b 4) (<= 0 t) (< t (* 4 words))))
(assert (and (ok c (* 4 words)) (ok s 8576) (ok o 69736) (= (mod s 16) 0)
 (sep c (* 4 words) s 8576) (sep c (* 4 words) o 69736) (sep s 8576 o 69736)))
"""
    props = {
        "valid_metadata_passes_all_guards": "(and (distinct pos cap) (<= (+ first 2048) words))",
        "every_iteration_takes_the_store": "(and (<= 0 cur) (< cur words) (<= (+ cur 1) words))",
        "next_length_and_offset": "(and (= (+ cur 1) (+ first (+ j 1))) (= (+ (* 4 j) 4) (* 4 (+ j 1))))",
        "loop_rank_and_terminal": "(and (< (- 2048 (+ j 1)) (- 2048 j)) (>= (- 2048 (+ j 1)) 0) (= (= (+ (* 4 j) 4) 8192) (= j 2047)))",
        "word_address_and_machine_width": "(and (= a (+ c (* first 4) (* j 4))) (ok a 4) (>= a c) (<= (+ a 4) (+ c (* 4 words))) (< words 18446744073709551616) (< (* 4 j) 8192))",
        "empty_published_range": "(not (published 0))",
        "one_more_word": "(= (published (+ j 1)) (or (published j) (and (<= (* cur 4) t) (< t (* (+ cur 1) 4)))))",
        "previous_bytes_survive": "(=> (published j) (< (+ c t) a))",
        "outside_record_survives": "(=> (not (published 2048)) (or (< (+ c t) a) (>= (+ c t) (+ a 4))))",
        "published_record_order": "(= (published 2048) (and (<= (* pos 229376) t) (< t (+ (* pos 229376) 8192))))",
        "source_key_or_value": "(ite (< j 1024) (and (<= 16488 (+ 16488 (* 4 j) b)) (< (+ 16488 (* 4 j) b) 20584)) (and (<= 20584 (+ 20584 (* 4 (- j 1024)) b)) (< (+ 20584 (* 4 (- j 1024)) b) 24680)))",
        "packed_layout": "(and (= (+ s 272 (* j 4) b) (ite (< j 1024) (+ s 272 (* j 4) b) (+ s 4368 (* (- j 1024) 4) b))) (<= (+ s 272 (* j 4) b 1) (+ s 8464)))",
        "staging_and_call_frames": "(and (= (mod (+ s 272) 16) 0) (= (mod (+ s 4368) 16) 0) (sep (+ s 272) 4096 (+ s 4368) 4096) (sep (+ s 272) 8192 (+ s 128) 8) (sep (+ s 272) 8192 s 8) (sep (+ s 272) 8192 o 69736))",
        "metadata_updates_separate": "(and (sep a 4 (+ o 80) 8) (sep a 4 (+ o 48) 8) (sep a 4 (+ s 272) 8192) (sep a 4 (+ o 8296) 8192) (sep (+ c t) 1 o 69736) (sep (+ c t) 1 s 8576))",
        "scratch_record_survives_to_attention": "(and (sep (+ s 272) 8192 a 4) (sep (+ s 272) 8192 (+ o 80) 8) (sep (+ s 272) 8192 (+ o 48) 8) (sep (+ s 272) 8192 s 8))",
        "attention_available": "(and (< pos 2048) (<= (* (+ (* pos 28) 1) 2048) (+ first 2048)) (= first (* pos 28 2048)))",
    }
    out = solve(
        solver,
        setup
        + "(check-sat)"
        + "".join(f"(push)(assert (not {p}))(check-sat)(pop)" for p in props.values()),
    )
    if out != ["sat"] + ["unsat"] * len(props):
        raise ValueError(f"KV geometry or induction {dict(zip(props, out[1:]))}")
    return list(props)


def mutations(step, mc, solver):
    def patch(code, start, addr, word):
        out = bytearray(code)
        struct.pack_into("<I", out, addr - start, word)
        return out

    out = {}
    for name, addr, op, where, claim in [
        ("wrong_key_source", 0xB3EF48, 0x8B1B0281, "key_staging", "source"),
        ("short_value_copy", 0xB3EF5C, 0x52810002, "value_staging", "bytes"),
        ("overwrite_key_staging", 0xB3EF58, 0x910002C0, "value_staging", "destination"),
        ("reversed_full_guard", 0xB3EF70, 0x54001A81, "full_position", "exact_guard"),
        ("accept_wrong_record_width", 0xB3EF84, 0xF110013F, "width", "exact_guard"),
        ("short_storage_threshold", 0xB3EF9C, 0xF110013F, "short_storage", "exact_guard"),
        ("skip_every_other_source", 0xB3EFB0, 0x9100214A, "next_word", "next_indices"),
        ("store_from_wrong_register", 0xB3EFD8, 0xB820792B, "last_word", "exact_write_relation"),
        ("fail_to_advance_used", 0xB3EFDC, 0xF9002A60, "next_word", "exact_write_relation"),
        ("advance_two_layers", 0xB3F008, 0x91000B49, "attention", "state_and_stack_argument"),
        ("wrong_attention_query", 0xB3F028, 0xAA1803E3, "attention", "all_register_arguments"),
        ("short_attention_output", 0xB3F034, 0x52808008, "attention", "state_and_stack_argument"),
    ]:
        answers = solve_cuts(patch(step, STEP, addr, op), solver, (where, claim))
        if answers != {where: {claim: "sat"}}:
            raise ValueError("undetected cache mutation " + name)
        out[name] = f"{where}.{claim}"
    for name, addr, op in [
        ("copy_wrong_inner_pair", 0xB8D358, 0xA9021C66),
        ("copy_wrong_final_pair", 0xB8D3A4, 0xA93F24A8),
    ]:
        checks, _ = execute(patch(mc, MEMCPY, addr, op))
        if checks["every_byte"]:
            raise ValueError("undetected copy mutation " + name)
        out[name] = "memcpy.every_byte"
    return out


def run(elf, solver, negative):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    parent = head_proof(elf, solver, False)
    entries = {}
    for filename, name in [
        ("embedding-layout.json", "model_step"),
        ("norm-call-layout.json", "norm"),
        ("attention-layout.json", "attention"),
    ]:
        entries[name] = json.loads((HERE / filename).read_text())[name]
    entries["memcpy"] = json.loads(integration.LAYOUT.read_text())["memcpy"]
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        integration.bind_code(elf, d, digest, entries)
        step, norm, mc = (
            (d / (name + ".bin")).read_bytes() for name in ("model_step", "norm", "memcpy")
        )
    s, _ = prefix(step, solver)
    h = Heads(s, step, norm).run()
    live = {
        19: Address("obj"),
        22: Address("stack", 272),
        25: Address("obj", 8296),
        26: 0,
        27: 16488,
    }
    if (
        not all(h.x[i] == v for i, v in live.items())
        or h.sp != Address("stack")
        or h.slots[Address("stack", 128), 8] != "pos"
    ):
        raise ValueError("previous head proof does not supply KV pointer and position state")
    result = solve_cuts(step, solver)
    if {v for g in result.values() for v in g.values()} != {"unsat"}:
        raise ValueError(f"native K/V counterexample {result}")
    copy, steps = execute(mc)
    if not all(copy.values()):
        raise ValueError("invalid 4096-byte copy")
    return {
        "elf_sha256": digest,
        "routine_sha256": {k: v["sha256"] for k, v in entries.items()},
        "previous_heads": parent["postcondition"],
        "copy": copy,
        "copy_instructions": steps,
        "cut_obligations": result,
        "induction_and_geometry": induction(solver),
        "controls": mutations(step, mc, solver) if negative else {},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
