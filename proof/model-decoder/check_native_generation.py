#!/usr/bin/env python3
"""Check the joins from an original generation entry to all ordinary returns."""

import argparse
import hashlib
import json
import os
from pathlib import Path

from check_decoder import HERE, ROOT
from check_first_max import run as selector
from check_generation_loop import run as subsequent
from check_generation_prefill import run as prefill
from generation_cleanup import run as cleanup
from generation_emission import run as emission


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(elf, solver, verus):
    ident = digest(elf)
    first = prefill(elf, solver, False)
    pick = selector(elf, solver, verus, False)
    emit = emission(elf, solver, False)
    loop = subsequent(elf, solver, False)
    tail = cleanup(elf, solver, False)
    require(
        all(p["elf_sha256"] == ident for p in (first, pick, emit, loop, tail)),
        "mixed ELF identities",
    )
    # Compare each fresh positive result with the previously qualified run.
    # The controls intentionally execute on mutated source or machine code.
    stages = (
        ("generation-prefill", "common_machine_results", first),
        ("first-max", "components", pick),
        ("generation-emission", "checked_result", emit),
        ("generation-loop", "common_machine_results", loop),
        ("generation-cleanup", "common_native_results", tail),
    )
    for name, key, replay in stages:
        record = json.loads((HERE / (name + "-evidence.json")).read_text())
        baseline = record[key]
        require(
            ident in {v["elf_sha256"] for v in record["images"].values()},
            name + " missing selected image",
        )
        require(
            set(baseline) == set(replay) - {"elf_sha256"},
            name + " changed report schema",
        )
        for field, expected in baseline.items():
            if field in ("controls", "semantic_instruction_controls"):
                continue
            if field == "source_induction":
                expected = {
                    **expected,
                    "checks": {"production": expected["checks"]["production"]},
                }
            require(replay[field] == expected, name + " changed " + field)
    text = {n: v["sha256"] for n, v in first["symbols"].items()}
    require(
        text == loop["symbols_sha256"]
        and all(text[n] == v["sha256"] for n, v in pick["symbols"].items())
        and all(text[n] == v for n, v in emit["bound_symbols"].items())
        and all(text[n] == v for n, v in tail["symbol_sha256"].items()),
        "different physical callees",
    )
    saved = {
        n: digest(HERE / n)
        for n in (
            "decoder-sequence-evidence.json",
            "decoder-composition-evidence.json",
            "first-max-evidence.json",
            "generation-emission-evidence.json",
            "kv-lifetime-evidence.json",
            "generation-cleanup-evidence.json",
        )
    }
    require(
        first["dependencies"] == saved
        and emit["selector_record_sha256"] == saved["first-max-evidence.json"]
        and emit["decoder_record_sha256"] == saved["decoder-composition-evidence.json"],
        "different predecessor",
    )
    saved["generation-prefill-evidence.json"] = digest(
        HERE / "generation-prefill-evidence.json"
    )
    saved["generation-loop-evidence.json"] = digest(
        HERE / "generation-loop-evidence.json"
    )
    require(
        loop["dependencies"]
        == {
            n: saved[n]
            for n in (
                "generation-prefill-evidence.json",
                "first-max-evidence.json",
                "generation-emission-evidence.json",
                "generation-cleanup-evidence.json",
            )
        },
        "different selector-loop predecessors",
    )
    sequence = json.loads((HERE / "decoder-sequence-evidence.json").read_text())
    step = json.loads((HERE / "decoder-composition-evidence.json").read_text())
    require(
        ident in sequence["selected_service_elf_sha256"]
        and sequence["one_step_record_sha256"]
        == saved["decoder-composition-evidence.json"]
        and 2048 == sequence["maximum_successful_calls"] == emit["maximum_capacity"]
        and sequence["finite_token_domain"] == [0, 151935]
        and sequence["physical_prefix_preserved"]
        and step["common_machine_results"]["symbols_sha256"]["model_step"]
        == text["model_step"],
        "wrong history bounds or decoder step",
    )
    require(
        first["first_max_pc"] == pick["symbols"]["first_max"]["pc"]
        and first["poll_event_mask"] == 0x2038
        and first["admitted_prefill_prompt_lengths"] == [1, 2047]
        and pick["vocabulary"] == 151936
        and pick["success_x0"] == "(index << 32) | 0xa00"
        and pick["nonfinite_x0"] == "0xa01"
        and pick["caller_nonfinite_payload"] == 10
        and set(pick["machine_cuts"]["caller_success"].values()) == {"unsat"},
        "inconsistent selection return",
    )
    rows = first["semantic_goals"]
    for phase in (
        "empty_prompt",
        "prompt_too_long",
        "invalid_token",
        "prefill_next",
        "prefill_last",
        "zero_budget",
        "full_context",
        "first_selector",
        "published_first_choice",
        "first_nonfinite",
    ):
        require(
            rows[phase + ".exact_path"] == "unsat",
            "missing prefill or first result: " + phase,
        )
    require(
        rows["published_first_choice.outgoing"] == "unsat"
        and emit["cut_after_selected_token_store"] == "0xb0dfb8"
        and emit["next_selection"] == "0xb0df90"
        and emit["entry_to_decoder_reset"] == "0xb0de20"
        and emit["entry_to_output_clear"] == "0xb0de10"
        and set(emit["claims"].values()) == {"unsat"},
        "different token or cleanup handoff",
    )
    require(
        loop["selector_header_pc"] == emit["next_selection"]
        and loop["published_pc"] == emit["cut_after_selected_token_store"]
        and loop["nonfinite_cleanup_pc"] == emit["entry_to_output_clear"]
        and loop["source_iteration_bound"] == "min(budget, capacity - prompt_length)"
        and all(
            loop["semantic_goals"][name] == "unsat"
            for name in (
                "published.token_and_budget",
                "published.token_store",
                "nonfinite.error_record",
                "nonfinite.save_bank",
                "continue.frame",
                "continue.next_index",
                "continue.no_store",
                "continue.remaining",
                "emission.partition",
            )
        ),
        "selector iteration or nonfinite return lost its frame, store or rank",
    )
    require(
        tail["emission_terminal_handoffs"] == 6
        and set(tail["routes_instructions_excluding_memset"])
        == {
            "keep_nonempty_logits",
            "keep_empty_logits",
            "clear_nonempty_logits",
            "clear_empty_logits",
        }
        and tail["decoder_reset"]["checked_capacities"] == [1, 2048]
        and tail["decoder_reset"]["cache_bytes_per_capacity"] == 229376
        and tail["decoder_reset"]["activation_bytes"] == 69632
        and tail["original_caller_sp_restored_bytes"] == 160,
        "inconsistent terminal cleanup or original return",
    )
    return {
        "elf_sha256": ident,
        "symbols_sha256": text,
        "dependencies": saved,
        "replayed_results_sha256": {
            n: hashlib.sha256(
                json.dumps(v, sort_keys=True, separators=(",", ":")).encode()
            ).hexdigest()
            for n, v in [
                ("prefill", first),
                ("selector", pick),
                ("emission", emit),
                ("subsequent_selector", loop),
                ("cleanup", tail),
            ]
        },
        "handoff_pcs": {
            "first_selector": first["first_max_pc"],
            "post_store": emit["cut_after_selected_token_store"],
            "next_selector": emit["next_selection"],
            "keep": emit["entry_to_decoder_reset"],
            "clear": emit["entry_to_output_clear"],
        },
        "capacity_interval": [1, 2048],
        "valid_vocab_size": pick["vocabulary"],
        "iteration_bound": loop["source_iteration_bound"],
        "finite_source_histories": "prompt + emitted.drop_last()",
        "completion_specification": "generation_verified::authorized",
        "external_poll": "ordinary ABI return with signed status and events; no progress or availability assumption",
        "previous_decoder_stack_suffix_bytes": tail[
            "previous_decoder_stack_suffix_bytes"
        ],
        "whole_application": False,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver.resolve(), a.verus), indent=2))
