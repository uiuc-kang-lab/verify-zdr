#!/usr/bin/env python3
"""Replay local ASID rollover and task-switch ordering in the selected public kernel."""

import argparse
import hashlib
import json
import sys
from importlib.metadata import version
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAGE = "proof/guest-worker-present-pte/evidence.json"
EXIT = "proof/guest-worker-exit-mm/evidence.json"
PARENTS = {
    PAGE: "8404c15f4dec467b0a7b577015cb83a7966d23de79b0a3cdd6b246832647c68d",
    EXIT: "486504612744cd1441451ba01b48ecb4ac4834a3531d25c90e16c3682030acb9",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def negatives(img):
    from image import require
    from width import Counterexample
    from triton import SOLVER
    from switching import switch
    from rollover import finish, one_cpu

    sol = SOLVER.Z3

    def wrong(name, pc, make, replay, exc, match):
        old = img.at(pc)
        word = make(int.from_bytes(old.bytes, "little"))
        (img.code[pc],) = img.cs.disasm(word.to_bytes(4, "little"), pc)
        try:
            replay()
        except exc as e:
            require(match in str(e), f"different control failure {name}: {e}")
            return name
        finally:
            img.code[pc] = old
        raise ValueError(name + " unexpectedly accepted")

    def sw(mode):
        return switch(img, sol, 8, True, True, mode)

    result = [
        wrong(
            "keep_nonzero_active_token_at_rollover",
            0x1C680,
            lambda _: 0xD2800028,
            lambda: one_cpu(img, sol, 8, True, False),
            Counterexample,
            "counterexample",
        ),
        wrong(
            "arm_only_first_64_cpus",
            0x1C744,
            lambda w: (w & ~(31 << 10)) | (31 << 10),
            lambda: finish(img, sol, 16),
            Counterexample,
            "counterexample",
        ),
        wrong(
            "retain_pending_bit_after_test",
            0x6FAED8,
            lambda _: 0xAA040042,
            lambda: sw("rollover"),
            Counterexample,
            "counterexample",
        ),
        wrong(
            "omit_local_vmalle1",
            0x1C2E8,
            lambda _: 0xD503201F,
            lambda: sw("rollover"),
            ValueError,
            "local invalidate/register order",
        ),
        wrong(
            "do_not_install_incoming_asid",
            0x1C7F0,
            lambda _: 0xAA0203E2,
            lambda: sw("rollover"),
            Counterexample,
            "counterexample",
        ),
        wrong(
            "lose_new_asid_pair_allocation",
            0x1C4E8,
            lambda _: 0xAA0203E1,
            lambda: sw("fresh"),
            Counterexample,
            "counterexample",
        ),
    ]
    require(sw("fast")["local_vmalle1"] == 0, "missing actual fast-path counterexample")
    return result + ["every_ordinary_context_switch_flushes"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--kernel", required=True, type=Path)
    p.add_argument("--source-root", type=Path, default=HERE.parents[1])
    p.add_argument("--out", required=True, type=Path)
    a = p.parse_args()
    root = a.source_root.resolve()
    for name, h in PARENTS.items():
        if digest(root / name) != h:
            raise ValueError("wrong predecessor " + name)
    page = json.loads((root / PAGE).read_bytes())
    exit_mm = json.loads((root / EXIT).read_bytes())
    deps = dict(page["semantics_sha256"])
    deps["proof/guest-worker-present-pte/page.py"] = page["article_sha256"]["page.py"]
    for name, h in deps.items():
        if digest(root / name) != h:
            raise ValueError("different kernel interpreter " + name)
    sys.path[:0] = [
        str(root / "proof/guest-worker-present-pte"),
        str(root / "proof/guest-worker-exit-mm"),
        str(root / "proof/client-p384-order"),
    ]
    from bounds import metadata
    from switching import switch
    from rollover import mask_scan, begin, one_cpu, finish
    from triton import SOLVER
    from image import Image, require

    tools = {n: version(n) for n in ("triton-library", "capstone")}
    require(tools == page["tools"], "different machine tools")
    require(
        digest(a.kernel) == page["kernel_sha256"] == exit_mm["kernel_sha256"],
        "different guest Image",
    )
    require(
        page["parents_sha256"] == {EXIT: PARENTS[EXIT]}
        and page["profiles"] == exit_mm["profiles"]
        and page["scope"]["present_pte_cleared"]
        and not page["scope"]["full_mm_helper_issues_tlbi"]
        and exit_mm["detach"]["current_task_mm_offset"] == 0x3C0
        and exit_mm["detach"]["active_mm_offset"] == 0x3C8,
        "mismatched worker or MM cut",
    )
    img = Image(a.kernel.read_bytes())

    def replay(s):
        return {
            "cpu_mask_iterator": [
                mask_scan(img, s, r, h)
                for r, hs in ((0, (0, 1, 2)), (1, (0, 2)), (2, (2,)))
                for h in hs
            ],
            "generation_rollover": [
                {
                    "bits": bits,
                    "begin": begin(img, s, bits),
                    "arm": finish(img, s, bits),
                    "per_cpu": [
                        one_cpu(img, s, bits, n, m)
                        for n, m in product((False, True), repeat=2)
                    ],
                }
                for bits in (8, 16)
            ],
            "context_switches": [
                switch(img, s, bits, upper, direct, mode)
                for bits, upper, direct, mode in product(
                    (8, 16),
                    (False, True),
                    (False, True),
                    ("rollover", "fresh", "no_pending", "fast"),
                )
            ],
        }

    numeric = replay(SOLVER.Z3)
    require(numeric == replay(SOLVER.BITWUZLA), "native solvers disagree")
    result = {
        "schema": "guest-worker-context-switch-v1",
        "parents_sha256": PARENTS,
        "semantics_sha256": deps,
        "article_sha256": {
            q: digest(HERE / q)
            for q in ("check.py", "bounds.py", "rollover.py", "switching.py")
        },
        "kernel_sha256": page["kernel_sha256"],
        "profiles": page["profiles"],
        "tools": tools,
        "solvers": ["Z3", "Bitwuzla"],
        "control": metadata(img),
        "native": numeric,
        "negative_controls": negatives(img),
        "scope": {
            "requires_completed_serialized_rollover": True,
            "requires_cpu_in_possible_mask": True,
            "requires_valid_cpu_offsets_and_runtime_objects": True,
            "requires_non_global_for_asid_separation": True,
            "hardware_tlb_effect_assumed": True,
            "ordinary_runtime_alternatives_match_image": True,
            "requires_no_allocator_generation_wraparound": True,
            "requires_different_incoming_user_mm": True,
            "departing_worker_mm_null_and_active_mm_owned": True,
            "first_activation_on_that_cpu": True,
            "pending_cpu_local_vmalle1_before_incoming_ttbr": True,
            "fast_path_issues_tlbi": False,
            "fresh_first_candidate_checked": True,
            "all_generations_asid_uniqueness": False,
            "remote_tlb_invalidation_proved": False,
            "all_aliases_revoked": False,
            "physical_erasure": False,
            "safe_reuse_proved": False,
            "deployed_kernel_selected": False,
        },
    }
    a.out.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(
        "A pending CPU issues its local VMALLE1 before installing the next ordinary user address space."
    )


if __name__ == "__main__":
    main()
