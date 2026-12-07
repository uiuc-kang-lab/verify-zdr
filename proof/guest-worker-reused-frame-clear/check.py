#!/usr/bin/env python3
"""Verify the same worker PFN from resident-PTE removal through a later page-clear return."""
import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
RELEASE = "proof/guest-worker-page-release/evidence.json"
FAULT = "proof/guest-worker-anonymous-pte/evidence.json"
WORD = "proof/cancelled-worker-return-word/evidence.json"
PARENTS = {
    RELEASE: "84e56c7fad081a7f36626f669d85c475c97aa9618fce2548498c84a350d54c54",
    FAULT: "ede10d97e60679ce7ce24672d15a4fa04dfdd6ea70bf1f1abe593d5f661b5a98",
    WORD: "891e1b4c40331c9600487679cf2fe8594753f59f0ffdb95033e380fe26688d5d",
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pinned(path, digest):
    require(sha(path) == digest, "different pinned input " + path.name)


def prefix_census(proved, start, word):
    require(len(word) == 8 and all(word[:3]) and not any(word[3:]), "different native word")
    table = []
    for case in proved:
        block = case["bytes_per_block"]
        num = case["blocks_to_complete"]
        known_zero_at = []
        arbitrary_zero_at = []
        prefixes = 0
        partial = 0
        for sp in range(0, 4096, 16):
            offset = (sp + start) % 4096
            require(offset % 16 == 8 and offset + 8 <= 4096, "word straddles its parent frame")
            first = offset // block + 1
            last = (offset + 7) // block + 1
            known_zero_at.append(first)
            arbitrary_zero_at.append(last)
            for completed in range(num + 1):
                # Apply the native bytewise prefix induction to each word byte.
                cursor = block * completed
                result = bytes(0 if offset + i < cursor else v for i, v in enumerate(word))
                require((result == word) == (completed < first)
                        and (not any(result)) == (completed >= first)
                        and (offset + 7 < cursor) == (completed >= last),
                        "prefix does not preserve the precise phase boundary")
                if not any(result) and completed < num:
                    partial += 1
                prefixes += 1
        table.append({"block_bytes": block, "blocks_in_frame": num, "sp_alignments": len(known_zero_at),
                      "known_word_first_all_zero_min_max": [min(known_zero_at), max(known_zero_at)],
                      "arbitrary_eight_bytes_fully_covered_min_max": [min(arbitrary_zero_at), max(arbitrary_zero_at)],
                      "stopped_prefixes": prefixes, "word_zero_before_full_clear": partial})
    return table


def negative_controls(img, solver):
    from continuation import induction, joined
    from width import Counterexample
    cases = [
        ("skip_next_zero_block", 0x6FAF3C, lambda word: word | (1 << 10), lambda: induction(img, solver, 4)),
        ("invert_loop_exit", 0x6FAF44, lambda word: word ^ 1, lambda: induction(img, solver, 1)),
        ("lose_actual_allocator_caller", 0x1B040, lambda word: word | (31 << 10),
         lambda: joined(img, solver, False)),
    ]
    for label, pc, mutation, check in cases:
        original = img.at(pc)
        word = mutation(int.from_bytes(original.bytes, "little"))
        (img.code[pc],) = img.cs.disasm(word.to_bytes(4, "little"), pc)
        try:
            check()
        except Counterexample:
            pass
        else:
            raise ValueError("unrejected native semantic mutation " + label)
        finally:
            img.code[pc] = original
    return [row[0] for row in cases]


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--kernel", type=Path, required=True)
    args.add_argument("--sources", type=Path, default=HERE.parents[1])
    args.add_argument("--out", type=Path)
    options = args.parse_args()
    root = options.sources.resolve()
    for name, pin in PARENTS.items():
        pinned(root / name, pin)
    parents = {name: json.loads((root / name).read_bytes()) for name in PARENTS}
    release, fault, word = (parents[name] for name in (RELEASE, FAULT, WORD))
    require(release["parents_sha256"][FAULT] == PARENTS[FAULT]
            and release["kernel_sha256"] == fault["kernel_sha256"] == word["kernel_sha256"],
            "predecessors use different allocator or kernel")
    versions = {name: version(name) for name in ("capstone", "triton-library")}
    require(versions == release["tools"] == fault["tools"], "different native proof tools")
    dependencies = dict(release["semantics_sha256"])
    dependencies["proof/guest-worker-page-release/release.py"] = release["article_sha256"]["release.py"]
    for name, digest in dependencies.items():
        pinned(root / name, digest)
    sys.path[:0] = [str(root / "proof" / name) for name in (
        "guest-worker-page-release", "guest-worker-anonymous-pte", "guest-worker-context-switch",
        "guest-worker-present-pte", "guest-worker-exit-mm", "client-p384-order")]
    from image import Image
    from triton import SOLVER
    from continuation import WORD_BELOW_SP, induction, joined

    pinned(options.kernel, release["kernel_sha256"])
    img = Image(options.kernel.read_bytes())
    def check(solver):
        iterations = [induction(img, solver, n) for n in range(10)]
        traces = [joined(img, solver, active) for active in (False, True)]
        return iterations, traces
    sizes, traces = check(SOLVER.Z3)
    require((sizes, traces) == check(SOLVER.BITWUZLA), "independent solver results differ")
    profiles = {}
    census = None
    for name, native in word["profiles"].items():
        source = release["profiles"][name]
        lower, upper = native["word_relative_to_close_sp"]
        require(source == fault["profiles"][name]
                and source["service_sha256"] == native["service_sha256"]
                and source["exit_syscall"] == native["exit_syscall"] == [94, 0]
                and source["retired_interval_relative_to_close_sp"] ==
                    native["retired_interval_relative_to_close_sp"] == [-11016, -2848]
                and lower == -WORD_BELOW_SP and upper == lower + 8,
                "different originating worker interval or word")
        current = prefix_census(sizes, lower, bytes.fromhex(native["little_endian_hex"]))
        require(census is None or current == census, "profiles have different stop geometry")
        census = current
        profiles[name] = {**source, "word_relative_to_close_sp": [lower, upper],
                          "public_word_hex_at_qualified_cancel_exit": native["little_endian_hex"]}
    require(set(profiles) == {"original", "framed"}, "missing service profile")
    result = {
        "schema": "guest-worker-reused-frame-clear-v1", "parents_sha256": PARENTS,
        "article_sha256": {name: sha(HERE / name) for name in ("check.py", "continuation.py")},
        "semantics_sha256": dependencies, "kernel_sha256": release["kernel_sha256"],
        "profiles": profiles, "tools": versions, "solvers": ["Z3", "Bitwuzla"],
        "native_traces": traces, "per_block": census,
        "negative_controls": negative_controls(img, SOLVER.BITWUZLA),
        "scope": {"original_resident_pte_to_reallocated_frame_clear_return": True,
                  "word_page_selected_by_original_worker_sp": True,
                  "arbitrary_initial_frame_contents_at_clear_entry": True,
                  "every_completed_zva_prefix": True, "requires_architectural_dc_zva_effect": True,
                  "requires_no_intervening_data_writes_for_known_word_before_clear": True,
                  "requires_stable_ordinary_final_reference_singleton_local_batch": True,
                  "requires_same_hot_head_cpu_zone_and_migration_type": True,
                  "requires_separated_metadata_and_faithful_temporal_cuts": True,
                  "horizon": "return to the original anonymous fault after __cpu_clear_user_page",
                  "return_before_pte_publication": True, "eventual_reallocation": False,
                  "publication_in_this_trace": False, "observed_deployed_disposal": False,
                  "physical_erasure": False, "private_value_survival": False,
                  "whole_interval_disposition": False},
    }
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if options.out:
        options.out.write_text(output)
    else:
        require(output == (HERE / "evidence.json").read_text(), "different frozen receipt")


if __name__ == "__main__":
    main()
