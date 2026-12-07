#!/usr/bin/env python3
"""Join the verified native layer/terminal interfaces to the production decoder recurrence."""

import argparse
import hashlib
import json
import os
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_embedding import bind as bind_embedding
from check_embedding import check as check_embedding
from check_layer_entry import run as check_layer_entry
from check_layer_output import run as check_layer_output
from check_terminal_logits import run as check_terminal_logits


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def hash_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def receipt(name, digest):
    data = json.loads((HERE / name).read_text())
    if "images" not in data:
        raise ValueError(f"{name} lacks checked images")
    match = [v for v in data["images"].values() if v.get("elf_sha256") == digest]
    require(len(match) == 1, f"{name} does not cover this exact ELF")
    return data


def all_proved(groups):
    require(
        groups and all(g and set(g.values()) == {"unsat"} for g in groups.values()),
        "unproved machine cut",
    )


def compose(elf, digest, prefix, suffix, last, verus, solver):
    parts = prefix["proof"]
    end = last["proof"]
    body = suffix["linked_checks"]
    require(
        suffix["position_domain"] == [0, 2047]
        and parts["position_count"] == 2048
        and parts["attention_heads"] == 16
        and body["complete_numeric_ffn_and_attention_replayed"],
        "missing numerical domain",
    )
    require(
        parts["cache_finish"] == body["published_cache"],
        "different publication postconditions",
    )
    all_proved(parts["cache_finish"])
    all_proved(body["cache_frame"])
    all_proved(body["output_through_backedge"])
    require(
        set(body["memory_frame"].values()) == {"unsat"}
        and parts["relative_index_invariants"] == body["cache_geometry"],
        "incomplete footprint or cache frame",
    )
    slots = sorted(
        parts["persistent_stack_offsets"] + parts["original_callee_save_offsets"]
    )
    require(
        slots == sorted(body["persistent_stack_offsets"]) and len(slots) == 32,
        "inconsistent persistent frame",
    )
    require(
        end["public_return"]["words"] == 151936
        and end["public_return"]["restored_registers"] == list(range(19, 31))
        and end["terminal_entry"] == "0xb3f28c"
        and end["public_return"]["return_pc"] == "0xb3f338",
        "wrong terminal interface",
    )
    all_proved(end["calls"])
    require(
        all(end["norm"].values()) and len(end["matrix_induction"]) == 19,
        "incomplete terminal kernels",
    )
    # Re-derive every positive cut on the current checkout. The proof records
    # also contain deliberately rejected mutations and some compressed tables.
    # JSON normalization converts tuples produced by the checkers to lists.
    current_prefix = json.loads(
        json.dumps(check_layer_entry(elf, solver, verus, False))
    )
    current_body = json.loads(json.dumps(check_layer_output(elf, solver, verus, False)))
    current_end = json.loads(json.dumps(check_terminal_logits(elf, solver, False)))
    rows = current_prefix.pop("layers")
    for report, published, negative in (
        (current_prefix, parts, "controls"),
        (current_body, body, "semantic_instruction_controls"),
        (current_end, end, "instruction_controls"),
    ):
        require(report.pop("elf_sha256") == digest, "different ELF in replay")
        del report[negative]
        require(
            report == {k: v for k, v in published.items() if k != negative},
            "current positive results differ from the published proof",
        )
    chain = []
    require(
        len(prefix["layer_weight_ranges"]) == len(body["layers"]) == 28,
        "wrong number of layers",
    )
    for i, (lo, hi) in enumerate(
        zip(prefix["layer_weight_ranges"], body["layers"], strict=True)
    ):
        base = 311164928 + 31461888 * i
        target = "0xb3f28c" if i == 27 else "0xb3ded4"
        require(
            lo["layer"] == rows[i]["layer"] == hi["index"] == i
            and rows[i]["weight_byte_base"] == base
            and rows[i]["output_matrix_descriptor"] == [2, base + 8390656, 4194304]
            and lo["model_byte_offset"] == base
            and lo["output_weight_byte_offset"]
            == hi["physical_output_matrix_first_byte"]
            == base + 8390656
            and hi["physical_ffn_norm_first_byte"] == base + 12585472
            and hi["input_rows"] == 4096
            and hi["next_pc"] == target,
            "different physical operands or successor in composed layer",
        )
        chain.append(target)
    entries = {}
    for n, sym in [
        ("embedding", "embedding"),
        ("embedding", "model_step"),
        ("norm-call", "norm"),
        ("attention", "attention"),
        ("matvec", "matvec"),
        ("ffn", "silu_mul"),
        ("norm-sqrt", "sqrtf"),
    ]:
        entries[sym] = json.loads((HERE / (n + "-layout.json")).read_text())[sym]
    entries["memcpy"] = json.loads(integration.LAYOUT.read_text())["memcpy"]
    hashes = {n: v["sha256"] for n, v in entries.items()}
    for component in (parts["symbols_sha256"], body["symbols"], end["symbols_sha256"]):
        require(
            all(hashes[n] == v for n, v in component.items()),
            "different binary at join",
        )
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        integration.bind_code(elf, d, digest, entries)
        root, code = bind_embedding(elf, d)
        require(root == digest, "different decoder at original entry")
        emb = check_embedding(code, solver)
    all_proved(emb)
    # These entry spill, caller, complete BF16 row and return judgements were
    # independently checked in the stock HOL kernel against these ELF bytes.
    prior = json.loads((HERE / "embedding-evidence.json").read_text())
    require(
        emb == prior["queries_each_elf"]
        and digest in {v["elf_sha256"] for v in prior["service_profiles"]}
        and prior["kernel_judgments"]
        == [
            "CANDIDATE_BF16_STEP_EMBEDDING_CALL",
            "CANDIDATE_BF16_EMBED_LANE",
            "CANDIDATE_BF16_EMBED_LOOP_1024",
            "CANDIDATE_BF16_EMBED_RETURN",
            "CANDIDATE_BF16_INITIAL_ACTIVATION",
        ]
        and prior["kernel_audit"]["hypotheses"]
        == prior["kernel_audit"]["free_variables"]
        == 0
        and prior["kernel_audit"]["check_axioms"],
        "different original embedding theorem",
    )
    return {
        "elf_sha256": digest,
        "symbols_sha256": hashes,
        "supporting_records_sha256": {
            n: hash_file(HERE / n)
            for n in (
                "embedding-evidence.json",
                "layer-entry-evidence.json",
                "layer-output-evidence.json",
                "terminal-logit-evidence.json",
            )
        },
        "normal_layer_successors": chain,
        "header_slots": slots,
        "embedding_checks": emb,
        "replayed_positive_components": [
            "embedding",
            "layer_entry",
            "layer_output",
            "terminal_logits",
        ],
        "width": 1024,
        "vocabulary": 151936,
        "layers": 28,
        "valid_positions": 2048,
        "checked_normal_bf16_step": True,
        "raw_public_logit_equality": True,
        "cache_equality": "source canonical cache; previous raw bytes preserved by the native publication frame",
        "whole_application": False,
        "physical_erasure": False,
    }


def run(elf, verus, solver):
    digest = hash_file(elf)
    require(digest in IMAGES, "unknown service executable")
    # Every component is independently replayable on the same bytes. This top
    # level checks their actual cut PCs, numerical scope, concrete geometry,
    # saved data and matching reports before using the source induction.
    prefix = receipt("layer-entry-evidence.json", digest)
    last = receipt("terminal-logit-evidence.json", digest)
    # The suffix record is defined by the joined all-layer output checker.
    suffix = receipt("layer-output-evidence.json", digest)
    return compose(elf, digest, prefix, suffix, last, verus, solver)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.verus, a.solver.resolve()), indent=2))
