#!/usr/bin/env python3
"""Check the measured guest's same-PFN release, hot-list allocation and next clear argument."""

import argparse
import hashlib
import json
import sys
from importlib.metadata import version
from pathlib import Path

HERE = Path(__file__).resolve().parent
PTE = "proof/guest-worker-present-pte/evidence.json"
FAULT = "proof/guest-worker-anonymous-pte/evidence.json"
PARENTS = {
    PTE: "8404c15f4dec467b0a7b577015cb83a7966d23de79b0a3cdd6b246832647c68d",
    FAULT: "ede10d97e60679ce7ce24672d15a4fa04dfdd6ea70bf1f1abe593d5f661b5a98",
}


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def controls(img, s):
    from release import release
    from width import Counterexample

    rows = [
        ("lose_original_gather_page", 0x143D74, lambda w: (w & ~31) | 31, True, False),
        (
            "increment_instead_of_drop_reference",
            0x11E12C,
            lambda w: w ^ (1 << 30),
            False,
            False,
        ),
        (
            "free_even_when_reference_survives",
            0x11E13C,
            lambda w: 0xD503201F,
            False,
            False,
        ),
        ("keep_old_hot_list_head", 0x115908, lambda w: (w & ~31) | 25, True, False),
        (
            "read_free_list_tail_instead_of_hot_head",
            0x11638C,
            lambda w: w + (1 << 10),
            True,
            True,
        ),
        (
            "lose_reacquired_page_reference",
            0x1161D8,
            lambda w: (w & ~31) | 31,
            True,
            True,
        ),
        (
            "clear_a_different_frame_after_ordinary_returns",
            0x147FE8,
            lambda w: (w & ~31) | 1,
            True,
            True,
        ),
    ]
    for name, pc, mutate, last, reuse in rows:
        before = img.at(pc)
        word = mutate(int.from_bytes(before.bytes, "little"))
        (img.code[pc],) = img.cs.disasm(word.to_bytes(4, "little"), pc)
        try:
            release(img, s, last, False, reuse)
        except Counterexample:
            pass
        else:
            raise ValueError("no semantic counterexample " + name)
        finally:
            img.code[pc] = before
    return [row[0] for row in rows]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-root", type=Path, default=HERE.parents[1])
    p.add_argument("--kernel", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    root = args.source_root.resolve()
    for name, pin in PARENTS.items():
        if digest(root / name) != pin:
            raise ValueError("different predecessor " + name)
    fault = json.loads((root / FAULT).read_bytes())
    page = json.loads((root / PTE).read_bytes())
    deps = dict(fault["semantics_sha256"])
    deps["proof/guest-worker-anonymous-pte/fault.py"] = fault["article_sha256"][
        "fault.py"
    ]
    for name, pin in deps.items():
        if digest(root / name) != pin:
            raise ValueError("different native interpreter " + name)
    sys.path[:0] = [
        str(root / "proof" / d)
        for d in (
            "guest-worker-anonymous-pte",
            "guest-worker-context-switch",
            "guest-worker-present-pte",
            "guest-worker-exit-mm",
            "client-p384-order",
        )
    ]
    from image import Image, require
    from triton import SOLVER
    from release import release

    sha = digest(args.kernel)
    versions = {n: version(n) for n in ("triton-library", "capstone")}
    require(
        sha == page["kernel_sha256"] == fault["kernel_sha256"]
        and versions == fault["tools"] == page["tools"],
        "different Image or symbolic tools",
    )
    require(
        page["profiles"] == fault["profiles"]
        and page["scope"]["present_pte_cleared"]
        and fault["scope"]["published_pte_non_global"]
        and fault["scope"]["dc_zva_coverage_bytes"] == 4096
        and fault["scope"]["published_frame_matches_cleared_frame"]
        and all(
            r["retired_interval_relative_to_close_sp"] == [-11016, -2848]
            for r in page["profiles"].values()
        ),
        "different retirement or clearing end",
    )
    img = Image(args.kernel.read_bytes())
    sites = {
        n: hex(img.symbol(n))
        for n in (
            "unmap_page_range",
            "tlb_finish_mmu",
            "tlb_flush_mmu_free",
            "free_pages_and_swap_cache",
            "release_pages",
            "free_hot_cold_page_list",
            "free_hot_cold_page",
            "get_page_from_freelist",
            "__alloc_pages_nodemask",
            "alloc_pages_vma",
            "__handle_mm_fault",
            "__cpu_clear_user_page",
        )
    }
    for pc, callee in (
        (0x1170AC, "get_page_from_freelist"),
        (0x171CE8, "__alloc_pages_nodemask"),
        (0x147FCC, "alloc_pages_vma"),
    ):
        img.block(pc, "call " + callee)

    def checked(s):
        return [
            release(img, s, last, active, reuse)
            for last, active, reuse in (
                (False, False, False),
                (False, True, False),
                (True, False, False),
                (True, True, False),
                (True, False, True),
                (True, True, True),
            )
        ]

    native = checked(SOLVER.Z3)
    require(native == checked(SOLVER.BITWUZLA), "solvers disagree")
    d = {
        "schema": "guest-worker-page-release-v1",
        "kernel_sha256": sha,
        "profiles": page["profiles"],
        "parents_sha256": PARENTS,
        "semantics_sha256": deps,
        "article_sha256": {n: digest(HERE / n) for n in ("release.py", "check.py")},
        "symbols": sites,
        "native": native,
        "tools": versions,
        "solvers": ["Z3", "Bitwuzla"],
        "negative_controls": controls(img, SOLVER.BITWUZLA),
        "scope": {
            "retired_interval_bytes": 8168,
            "frame_bytes": 4096,
            "gather_count_at_checked_release": 1,
            "held_reference_blocks_allocator_release": True,
            "last_reference_enters_percpu_hot_list": True,
            "reached_matching_allocation_returns_original_pfn": True,
            "next_anonymous_clear_receives_same_pfn": True,
            "native_stores_before_clear_classified_as_metadata": True,
            "requires_ordinary_stable_anon_page_and_helpers": True,
            "requires_selected_singleton_full_mm_gather": True,
            "requires_same_cpu_zone_migration_class_and_intact_hot_head": True,
            "requires_outer_allocators_reach_checked_cuts": True,
            "requires_architectural_and_noninterference_conditions_for_zero_publication": True,
            "requires_progress_past_each_cut": True,
            "observed_reallocation": False,
            "guaranteed_eventual_reuse": False,
            "other_reallocation_paths_proved": False,
            "all_aliases_revoked": False,
            "remote_tlb_invalidation_proved": False,
            "dma_exclusion_proved": False,
            "physical_erasure": False,
            "safe_reuse_proved": False,
        },
    }
    args.out.write_text(json.dumps(d, sort_keys=True, indent=2) + "\n")
    print(
        "A final reference can return the old worker PFN to the per-CPU list and an eligible later fault clears that same page."
    )


if __name__ == "__main__":
    main()
