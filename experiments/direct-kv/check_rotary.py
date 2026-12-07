#!/usr/bin/env python3
"""Verify all 24 candidate BF16 head normalizations, rotations and caller state."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from check_numerical import ROOT, bind, changed, require
from rotary_machine import execute, profile
from rotary_prefix import run as prefix
from check_decoder import integration
from check_heads import fp_checks, source_table, values
from check_large_zero import solve
from check_norm_body import prove, full_trace_queries
from head_path import ROPE
from kv_lifetime_machine import decoded
from norm_body import NormLayout


def geometry(solver):
    setup = """(set-logic QF_LIA)
(declare-const h Int)(declare-const i Int)(declare-const p Int)(declare-const l Int)
(assert (and (<= 0 h)(< h 24)(<= 0 i)(< i 128)(<= 0 p)(< p 2048)(<= 0 l)(< l 28)))
(define-fun lane () Int (+ 8296 (* h 512) (* i 4)))
(define-fun tableaddr () Int (+ (* p 512)(* 8 (mod i 64))))
(define-fun layer () Int (+ 311164928 (* l 31461888)))
"""
    props = {
        "head_extent": "(ite (< h 16) (and (<= 8296 lane)(<= (+ lane 4) 16488)) (and (<= 16488 lane)(<= (+ lane 4) 20584)))",
        "distinct_outputs": "(and (= (div (- lane 8296) 512) h)(= (mod (div (- lane 8296) 4) 128) i))",
        "physical_frame": "(and (= (+ 264 24) 288)(= (+ 288 512) 800)(<= 800 816)(= (+ 816 96) 912)(<= 288 (+ 288 (* i 4)))(<= (+ 288 (* i 4) 4) 800))",
        "coefficient_extent": "(and (<= 0 tableaddr)(<= (+ tableaddr 8) 1048576)(= tableaddr (* 8 (+ (* p 64) (mod i 64)))))",
    }
    # The two source scale vectors start after the output matrix at +0xc00800.
    props["relative_weight_ranges"] = (
        f"(and (= (+ {0x800800} 4194304) {0xC00800})(= (+ {0xC00800} 256) {0xC00900})(<= (+ layer {0xC00900} 256) (+ layer 31461888))(<= (+ layer 31461888) (- 1192099840 2048)))"
    )
    answers = solve(
        solver,
        setup
        + "(check-sat)\n"
        + "".join(f"(push)(assert (not {q}))(check-sat)(pop)" for q in props.values()),
    )
    require(answers == ["sat"] + ["unsat"] * len(props), "rotary geometry")
    return list(props)


def negatives(step, body, entries, table, original, solver):
    out = {}

    def alter(off, mask, value):
        w = struct.unpack_from("<I", step, off)[0]
        return changed(step, off, (w & ~mask) | value)

    for name, off, w in [
        ("add_lower_split_products", 0x85C, 0x4E25D481),
        ("subtract_upper_split_products", 0x860, 0x4EA0D460),
    ]:
        alt = changed(step, off, w)
        z, r = execute(entries, alt, body)
        require(not r["all_3072_rotated_words"], "lost mutation " + name)
        changed_words = sum(
            a != b
            for a, b in zip(values(original, table), values(z, table), strict=True)
        )
        require(changed_words > 0, "no finite witness " + name)
        out[name] = {"finite_position_17_words_changed": changed_words}
    for name, off, mask, value, reason in [
        ("use_key_scale_for_query", 0x7A4, 0xFFFF << 5, 0x900 << 5, "norm weights"),
        ("truncate_norm_length", 0x7D4, 0xFFFF << 5, 127 << 5, "norm ABI"),
    ]:
        try:
            execute(entries, alter(off, mask, value), body)
        except ValueError as exc:
            require(reason in str(exc), str(exc))
        else:
            raise ValueError("surviving " + name)
        out[name] = reason
    _, r = execute(entries, alter(0x11F8, 4095 << 10, (184 // 8) << 10), body)
    require(not r["post_head_registers"], "surviving format reload")
    out["return_layer_as_format"] = "post_head_registers"
    pc = int(entries["model_step"]["pc"], 16)
    for name, off, mask, val, group, claim in [
        (
            "half_position_stride",
            0x108,
            63 << 10,
            8 << 10,
            "embedding_return",
            "saved_224",
        ),
        ("save_wrong_projection_output", 0x14C, 31, 8, "embedding_return", "saved_168"),
    ]:
        r = prefix(decoded(alter(off, mask, val), pc), entries, solver, (group, claim))
        require(r == {group: {claim: "sat"}}, name)
        out[name] = group + "." + claim
    return out


def run(elf, solver, controls):
    with tempfile.TemporaryDirectory() as temp:
        digest, e, raw = bind(elf, Path(temp))
    m = profile(e)
    step = raw["model_step"]
    norm = raw["norm"]
    table = integration.native.elf._linked_data(elf.read_bytes(), ROPE, 1048576, 4)
    require(table == source_table(), "source and physical coefficient table")
    prefix_facts = prefix(decoded(step, m.STEP), e, solver)
    require(
        all(v == "unsat" for g in prefix_facts.values() for v in g.values()),
        f"candidate rotary prefix: {prefix_facts}",
    )
    z, r = execute(e, step, norm)
    require(all(r.values()), f"candidate head terms: {r}")
    layout = NormLayout(
        m.NORM, int(e["sqrtf"]["pc"], 16), m.NORM + 0xDC, m.NORM + 0x68, m.NORM + 0x1A8
    )
    returns = {}
    for lr in sorted(set(m.LINKS)):
        properties, counts = prove(norm, 128, lr, layout)
        require(all(properties.values()), f"width-128 return {lr:#x}")
        returns[hex(lr)] = counts
    return {
        "elf_sha256": digest,
        "decoder_sha256": e["model_step"]["sha256"],
        "table_sha256": hashlib.sha256(table).hexdigest(),
        "table_words": len(table) // 4,
        "entry_prefix": prefix_facts,
        "caller_instructions": z.instructions,
        "head_properties": r,
        "word_count": {
            "rotated": 3072,
            "value_kept": 1024,
            "physical_calls": len(z.calls),
        },
        "scale_and_position_bounds": geometry(solver),
        "norm_returns": returns,
        "full_norm_dataflow": full_trace_queries(norm, solver, 128, m.LINKS[0], layout),
        "fp": fp_checks(solver),
        "mutations": negatives(step, norm, e, table, z, solver) if controls else {},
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
