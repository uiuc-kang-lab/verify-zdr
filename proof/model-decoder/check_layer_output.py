#!/usr/bin/env python3
"""Join every checked BF16 layer entry to the real FFN backedge or terminal dispatch."""

import argparse
import hashlib
import json
import os
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_ffn import patch
from check_ffn import run as ffn
from check_heads import result as head_results
from head_path import Heads
from layer_cache import finish, geometry
from layer_entry import initial, layer, require
from layer_output import (
    PERSISTENT,
    cache_carry,
    check_preappend,
    memory_frame,
    output_and_ffn,
)
from norm_call_path import STEP


def controls(step, mc, solver):
    out = {}
    for name, pc, op, stage, prop in [
        (
            "lose_rotary_index_at_cache_entry",
            0xB3EF44,
            0x52820015,
            "key",
            "persistent_registers",
        ),
        (
            "damage_query_pointer_on_publication",
            0xB3F008,
            0x91000759,
            "layer_lt_27",
            "persistent_registers",
        ),
        (
            "overwrite_saved_fp_during_cache_publish",
            0xB3F008,
            0x9100075D,
            "layer_lt_27",
            "persistent_registers",
        ),
        (
            "rollover_writes_wrong_owner_field",
            0xB3F000,
            0xF9000548,
            "layer_27",
            "all_writes",
        ),
    ]:
        b = patch(step, STEP, pc, op)
        groups, _ = cache_carry(b, mc, solver)
        require(groups[stage][prop] == "sat", f"{name} survived {stage}.{prop}")
        out[name] = f"{stage}.{prop}"
    for name, pc, op, stage, prop in [
        (
            "lose_index_at_backedge",
            0xB3F278,
            0x910443F5,
            "ffn_next_layer",
            "persistent_registers",
        ),
        (
            "lose_query_pointer_at_backedge",
            0xB3F278,
            0x910443F9,
            "ffn_last_layer",
            "persistent_registers",
        ),
        (
            "lose_outer_frame_at_backedge",
            0xB3F278,
            0x910443FD,
            "ffn_last_layer",
            "persistent_registers",
        ),
        (
            "saved_rotary_limit_from_wrong_slot",
            0xB3F274,
            0xF9403BFC,
            "ffn_next_layer",
            "restored_live",
        ),
        (
            "overwrite_persistent_output_pointer",
            0xB3F1D0,
            0xF9004BF8,
            "ffn_next_layer",
            "persistent_slots",
        ),
    ]:
        b = patch(step, STEP, pc, op)
        groups = output_and_ffn(b, solver)
        require(groups[stage][prop] == "sat", f"{name} survived {stage}.{prop}")
        out[name] = f"{stage}.{prop}"
    return out


def check_rows(step, norm, solver):
    template, _ = initial(step, solver)
    rows = []
    for l in range(28):
        state, operands = layer(step, norm, solver, template, l, run_heads=False)
        h = Heads(state, step, norm).run()
        require(
            all(head_results(h).values()),
            f"native head value/rotary mismatch at layer {l}",
        )
        check_preappend(h, l, template)
        rows.append(
            {
                "index": l,
                "physical_output_matrix_first_byte": 311164928 + 31461888 * l + 8390656,
                "physical_ffn_norm_first_byte": 311164928 + 31461888 * l + 12585472,
                "input_rows": sum(x[1] for x in operands[1:]),
                "next_pc": "0xb3ded4" if l < 27 else "0xb3f28c",
            }
        )
    return rows


def run(elf, solver, verus, negative):
    with elf.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    require(digest in IMAGES, "unrecognized service ELF")
    entries = {}
    for key, fn in [
        ("model_step", "embedding"),
        ("norm", "norm-call"),
        ("attention", "attention"),
        ("matvec", "matvec"),
        ("silu_mul", "ffn"),
    ]:
        entries[key] = json.loads((HERE / (fn + "-layout.json")).read_text())[key]
    entries["memcpy"] = json.loads(integration.LAYOUT.read_text())["memcpy"]
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        integration.bind_code(elf, d, digest, entries)
        step, norm, mc = [
            (d / (n + ".bin")).read_bytes() for n in ("model_step", "norm", "memcpy")
        ]
    # This replay covers the linked, length-independent numerical callee contracts,
    # full softmax, both residual loops and their exact physical write frames.
    prior = ffn(elf, solver, verus, False)
    require(
        prior["source_attention_return"]
        and all(prior["activation_value_cases"].values())
        and prior["elf_sha256"] == digest
        and all(prior["symbols"][k] == entries[k]["sha256"] for k in prior["symbols"]),
        "unavailable native FFN/attention predecessor",
    )
    rows = check_rows(step, norm, solver)
    cache, steps = cache_carry(step, mc, solver)
    edge = output_and_ffn(step, solver)
    frame = memory_frame(solver)
    published = finish(step, solver)
    require(
        all(
            ans == "unsat"
            for groups in [cache, edge, published]
            for group in groups.values()
            for ans in group.values()
        )
        and set(frame.values()) == {"unsat"},
        "unproved layer frame or edge",
    )
    return {
        "elf_sha256": digest,
        "symbols": {k: v["sha256"] for k, v in entries.items()},
        "layers": rows,
        "persistent_stack_offsets": list(PERSISTENT),
        "published_cache": published,
        "cache_geometry": geometry(solver),
        "cache_frame": cache,
        "copy_steps": steps,
        "output_through_backedge": edge,
        "memory_frame": frame,
        "complete_numeric_ffn_and_attention_replayed": True,
        "semantic_instruction_controls": controls(step, mc, solver) if negative else {},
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
    print(json.dumps(run(a.elf, a.solver.resolve(), a.verus, a.controls), indent=2))
