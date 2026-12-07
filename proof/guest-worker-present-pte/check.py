#!/usr/bin/env python3
"""Verify a reached normal user PTE transition directly in the frozen public guest kernel."""

import argparse
import hashlib
import json
import sys
from importlib.metadata import version
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARENT = "proof/guest-worker-exit-mm/evidence.json"
PARENT_PIN = "486504612744cd1441451ba01b48ecb4ac4834a3531d25c90e16c3682030acb9"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def negatives(img, solver):
    from image import require
    from width import Counterexample
    from page import normal_walk, present_clear, advance, full_mm_tlb

    def reject(name, pc, transform, fn):
        original = img.at(pc)
        word = transform(int.from_bytes(original.bytes, "little"))
        [img.code[pc]] = img.cs.disasm(word.to_bytes(4, "little"), pc)
        try:
            fn()
        except Counterexample:
            return name
        finally:
            img.code[pc] = original
        raise ValueError("missing counterexample to " + name)

    results = [
        reject(
            "different_virtual_page_index",
            0x143A68,
            lambda x: x + (1 << 16) + (1 << 10),
            lambda: normal_walk(img, solver, False),
        ),
        reject(
            "publish_nonzero_pte",
            0x143C68,
            lambda x: 0xD2800020,
            lambda: present_clear(img, solver, True),
        ),
        reject(
            "lose_returned_old_descriptor",
            0x143C80,
            lambda x: (x & ~31) | 31,
            lambda: present_clear(img, solver, True),
        ),
        reject(
            "narrower_than_page_gather_update",
            0x143C90,
            lambda x: 0xAA0003E0,
            lambda: present_clear(img, solver, False),
        ),
        reject(
            "advance_resident_slot_by_four",
            0x143B20,
            lambda x: x - (4 << 10),
            lambda: advance(img, solver, True, True),
        ),
    ]
    # An unconditional TLBI claim is falsified by the actual selected helper.
    require(
        full_mm_tlb(img, solver, True)["tlbi_instructions"] == 0,
        "no counterexample to claimed immediate full-mm TLBI",
    )
    return results + ["mandatory_tlbi_on_the_full_mm_helper"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--kernel", required=True, type=Path)
    p.add_argument("--source-root", type=Path, default=HERE.parents[1])
    p.add_argument("--out", required=True, type=Path)
    a = p.parse_args()
    root = a.source_root.resolve()
    receipt = root / PARENT
    if digest(receipt) != PARENT_PIN:
        raise ValueError("different guest kernel parent")
    parent = json.loads(receipt.read_bytes())
    deps = dict(parent["semantics_sha256"])
    deps["proof/guest-worker-exit-mm/image.py"] = parent["article_sha256"]["image.py"]
    for path, expected in deps.items():
        if digest(root / path) != expected:
            raise ValueError("different interpreter input " + path)
    sys.path[:0] = [
        str(root / "proof/guest-worker-exit-mm"),
        str(root / "proof/client-p384-order"),
    ]
    from image import Image, require
    from anatomy import inspect
    from page import (
        normal_walk,
        present_clear,
        advance,
        full_mm_tlb,
        retired_page_geometry,
    )
    from triton import SOLVER

    tools = {n: version(n) for n in ("capstone", "triton-library")}
    require(tools == parent["tools"], "different machine semantics")
    require(digest(a.kernel) == parent["kernel_sha256"], "different guest Image")
    img = Image(a.kernel.read_bytes())
    inputs = parent["profiles"]
    require(
        set(inputs) == {"framed", "original"}
        and all(
            row["exit_syscall"] == [94, 0]
            and row["retired_interval_relative_to_close_sp"] == [-11016, -2848]
            for row in inputs.values()
        ),
        "different worker memory scope",
    )
    interval = inputs["original"]["retired_interval_relative_to_close_sp"]
    require(
        parent["native_proof"]["retired_range"]["call"] == "unmap_page_range"
        and img.symbol("unmap_page_range")
        == int(parent["link_time_symbols_as_image_offsets"]["unmap_page_range"], 16)
        and parent["scope"]["pte_removal_proved"] is False,
        "missing prior unmap request",
    )

    def checked(solver):
        return {
            "walk_steps_for_short_and_long_top_level_range": [
                normal_walk(img, solver, b) for b in (False, True)
            ],
            "present_loop_and_segment_end_clear_steps": [
                present_clear(img, solver, b) for b in (True, False)
            ],
            "segment_continuation_steps": [
                {"resident": r, "more": more, "steps": advance(img, solver, r, more)}
                for r in (False, True)
                for more in (False, True)
            ],
            "full_mm_tlb_cuts": [full_mm_tlb(img, solver, b) for b in (False, True)],
            "retired_geometry": retired_page_geometry(img, solver, interval),
        }

    native = checked(SOLVER.Z3)
    require(native == checked(SOLVER.BITWUZLA), "native solvers disagree")
    result = {
        "schema": "guest-worker-present-pte-v1",
        "parents_sha256": {PARENT: PARENT_PIN},
        "article_sha256": {
            n: digest(HERE / n) for n in ("check.py", "page.py", "anatomy.py")
        },
        "semantics_sha256": deps,
        "kernel_sha256": parent["kernel_sha256"],
        "profiles": inputs,
        "sites": inspect(img),
        "numeric": native,
        "controls": negatives(img, SOLVER.Z3),
        "tools": tools,
        "solvers": ["Z3", "Bitwuzla"],
        "scope": {
            "page_bytes": 4096,
            "pte_bytes": 8,
            "table_levels": 3,
            "index_bits": [30, 21, 12],
            "present_pte_cleared": True,
            "old_word_retained_in_kernel_frame": True,
            "first_segment_walk_from_unmap_page_range": True,
            "later_segment_requires_reached_cursor": True,
            "requires_normal_user_ram_descriptor": True,
            "requires_stable_locked_table": True,
            "prefix_progress_requires_holes_or_simple_anonymous_pages_and_batch_space": True,
            "requires_same_current_mm_and_vma_tables": True,
            "full_mm_helper_issues_tlbi": False,
            "remote_tlb_invalidation_proved": False,
            "all_aliases_revoked": False,
            "physical_erasure": False,
            "safe_reuse_proved": False,
            "deployed_kernel_selected": False,
        },
    }
    a.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(
        "The reached present user leaf becomes zero; its full-mm TLB-only helper issues no TLBI."
    )


if __name__ == "__main__":
    main()
