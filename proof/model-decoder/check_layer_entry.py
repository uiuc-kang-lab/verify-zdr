#!/usr/bin/env python3
"""Check all 28 BF16 layer prefixes, the cache rollover and the linked attention result."""

import argparse
import hashlib
import json
import os
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_softmax import run as attention
from kv_copy import MEMCPY
from kv_copy import execute as copy_record
from kv_cuts import ATTENTION, BEGIN, DONE, GUARD, LOOP, CacheCut
from layer_cache import finish, geometry
from layer_entry import PERSISTENT, initial, layer, require
from norm_call_path import STEP


def cache_frames(code):
    regions = [
        (BEGIN, {MEMCPY}, []),
        (0xB3EF54, {MEMCPY}, []),
        (GUARD, {LOOP}, [False] * 5),
        (LOOP, {LOOP}, [False, False, False]),
        (LOOP, {DONE}, [False, False, True]),
        (DONE, {ATTENTION}, [True]),
        (DONE, {ATTENTION}, [False]),
    ]
    for pc, stops, branches in regions:
        s = CacheCut(code, pc).go(stops, branches)
        require(
            s.sp == "sp" and not (s.written & {19, 20, 21, 23, 24, 25, 26, 27, 28, 29}),
            "clobbered caller register",
        )
    return len(regions)


def controls(code, norm, solver, template):
    evidence = {}

    def patch(pc, ins):
        altered = bytearray(code)
        require(
            struct.unpack_from("<I", altered, pc - STEP)[0] != ins, "vacuous control"
        )
        struct.pack_into("<I", altered, pc - STEP, ins)
        return altered

    # At layer zero the multiplication by its layer index hides a wrong stride.
    alt = patch(0xB3DEE0, 0x72A01E28)
    layer(alt, norm, solver, template, 0, False)
    for name, altered, index, heads, reason in [
        (
            "layer_stride_aliases_at_zero",
            alt,
            1,
            False,
            "wrong layer weight descriptor",
        ),
        (
            "wrong_query_row_count",
            patch(0xB3E40C, 0x52808004),
            27,
            False,
            "wrong BF16 operands",
        ),
        (
            "truncated_output_descriptor",
            patch(0xB3E488, 0x52A00409),
            13,
            True,
            "wrong saved FFN or attention output descriptor",
        ),
        (
            "wrong_next_layer_register",
            patch(0xB3DEE4, 0xF9004FF0),
            27,
            True,
            "wrong cache/attention/projection live register",
        ),
    ]:
        try:
            layer(altered, norm, solver, template, index, heads)
        except ValueError as err:
            require(reason in str(err), f"{name}: unexpected failure {err}")
        else:
            raise ValueError(f"accepted {name}")
        evidence[name] = reason
    rollover = finish(patch(0xB3EFFC, 0x91000908), solver, concrete_witness=True)
    require(
        set(rollover["next_layer"].values()) == {"unsat"}
        and rollover["rollover"]["new_position_pending_and_stack_argument"] == "sat",
        "rollover increment lacks counterexample",
    )
    evidence["incorrect_increment_only_on_last_layer"] = "SAT on layer 27"
    return evidence


def run(elf, solver, verus, negative):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unrecognized service ELF")
    prior = attention(elf, solver, verus, False)
    require(
        prior["whole_bounded_attention_return"] and prior["legal_positions"] == 2048,
        "missing numeric attention result",
    )
    layouts = {}
    for name, filename in [
        ("model_step", "embedding"),
        ("norm", "norm-call"),
        ("attention", "attention"),
    ]:
        layouts[name] = json.loads((HERE / (filename + "-layout.json")).read_text())[
            name
        ]
    layouts["memcpy"] = json.loads(integration.LAYOUT.read_text())["memcpy"]
    with tempfile.TemporaryDirectory() as tmp:
        temp = Path(tmp)
        integration.bind_code(elf, temp, digest, layouts)
        step, norm, mc = [
            (temp / (n + ".bin")).read_bytes() for n in ("model_step", "norm", "memcpy")
        ]
    require(
        layouts["attention"]["sha256"] == prior["attention_sha256"], "wrong live callee"
    )
    template, position = initial(step, solver)
    rows = [layer(step, norm, solver, template, l) for l in range(28)]
    obligations = finish(step, solver)
    require(
        all(ans == "unsat" for group in obligations.values() for ans in group.values()),
        "wrong layer publication",
    )
    cp, steps = copy_record(mc)
    require(all(cp.values()), "invalid linked memcpy")
    return {
        "elf_sha256": digest,
        "symbols_sha256": {n: v["sha256"] for n, v in layouts.items()},
        "layers": rows,
        "persistent_stack_offsets": PERSISTENT,
        "original_callee_save_offsets": list(range(8480, 8576, 8)),
        "position_relations": position,
        "cache_finish": obligations,
        "relative_index_invariants": geometry(solver),
        "cache_register_frame_cuts": cache_frames(step),
        "linked_copy_steps": steps,
        "linked_copy": cp,
        "attention_heads": prior["heads"],
        "position_count": prior["legal_positions"],
        "attention_equality": prior["output_equality"],
        "controls": controls(step, norm, solver, template) if negative else {},
        "entry_condition": "original persistent fields at the legal layer header; the corresponding hidden activation and cache prefix",
        "complete_28_layer_induction": False,
        "whole_application": False,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.verus, a.controls), indent=2))
