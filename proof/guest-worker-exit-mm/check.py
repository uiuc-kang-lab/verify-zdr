#!/usr/bin/env python3
"""Replay the published guest kernel's conditional worker-address-space exit cuts."""

import argparse
import hashlib
import json
import sys
from importlib.metadata import version
from pathlib import Path

HERE = Path(__file__).resolve().parent
BOOT = "proof/eif-bootstrap-identity/evidence.json"
WORKER = "proof/cancelled-worker-lifetime/evidence.json"
PARENTS = {
    BOOT: "0a8c50df443036c048737f2d1cde89d4508c3a19c759b3ec699a0a0d76607edf",
    WORKER: "999d72c3d740efb7b75e69ed881d4380b01b85f7bb13b51c64c8c130399dbab1",
}
HELPERS = {
    "proof/client-p384-order/binding.py": "28b0a36af8a2f8296ab25373414f4bcfe3f058fd0655c1704cf58cc55d66c01b",
    "proof/client-p384-order/width.py": "e781ac51109ffb1a57f7c4e6c71fe56972784154218ab0360dcee16d574d91b5",
}


def negative_controls(img, interval):
    from image import require
    from width import Counterexample
    from native import transfer, range_for_stack, vma_step
    from cuts import dispatch, detach
    from triton import SOLVER

    def wrong_word(label, pc, word, check, expected, cause):
        orig = img.at(pc)
        [img.code[pc]] = img.cs.disasm(word.to_bytes(4, "little"), pc)
        try:
            check()
        except expected as e:
            require(
                cause in str(e), label + " rejected for unrelated reason: " + str(e)
            )
            return label
        else:
            raise ValueError(label + " unexpectedly passed")
        finally:
            img.code[pc] = orig

    # All mutations are local changes to the proof's decoded instruction view.
    # Neither the kernel image nor a running machine is modified.
    return [
        wrong_word(
            "dispatch_loads_neighboring_table_page",
            0x3A80,
            0x9000001B,
            lambda: dispatch(img),
            ValueError,
            "native cut",
        ),
        wrong_word(
            "nonnull_exit_skips_detachment",
            0x28354,
            0x340001E1,
            lambda: detach(img),
            ValueError,
            "bypasses",
        ),
        wrong_word(
            "old_task_mm_never_clears",
            0x28358,
            0xD503201F,
            lambda: transfer(img, SOLVER.Z3, False),
            Counterexample,
            "counterexample",
        ),
        wrong_word(
            "nonlast_mm_user_count_unchanged",
            0x21804,
            0x51000042,
            lambda: transfer(img, SOLVER.Z3, False),
            Counterexample,
            "counterexample",
        ),
        wrong_word(
            "vma_iterator_loses_successor",
            0x1443D8,
            0xAA1F03F3,
            lambda: vma_step(img, SOLVER.Z3, True),
            Counterexample,
            "counterexample",
        ),
        wrong_word(
            "request_discards_vma_lower_bound",
            0x144090,
            0xAA1F03E2,
            lambda: range_for_stack(img, SOLVER.Z3, interval),
            Counterexample,
            "counterexample",
        ),
    ]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--kernel", required=True, type=Path)
    p.add_argument("--source-root", type=Path, default=HERE.parents[1])
    p.add_argument("--out", required=True, type=Path)
    args = p.parse_args()
    root = args.source_root.resolve()
    for name, pin in (PARENTS | HELPERS).items():
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != pin:
            raise ValueError("different proof input " + name)
    packages = {dep: version(dep) for dep in ("triton-library", "capstone")}
    if packages != {"triton-library": "1.0.0rc4", "capstone": "5.0.6"}:
        raise ValueError("different toolchain")
    sys.path.insert(0, str(root / "proof/client-p384-order"))
    from image import Image, digest, require
    from native import range_for_stack, syscall_to_exit, transfer, vma_step
    from cuts import dispatch, detach
    from triton import SOLVER

    boot = json.loads((root / BOOT).read_bytes())
    worker = json.loads((root / WORKER).read_bytes())
    data = args.kernel.read_bytes()
    kernel = digest(data)
    published = boot["published_aarch64_blobs"]["Image"]
    require(
        published["bytes"] == len(data)
        and published["sha256"] == boot["components"]["kernel"]["sha256"] == kernel
        and hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        == published["git_blob"],
        "wrong published ARM64 Image",
    )
    profiles = {}
    checked_interval = None
    for key, row in worker["profiles"].items():
        half = row["retired_snapshot"]["half_open_interval"]
        require(
            half == [-11016, -2848]
            and all(r["exit_syscall"] == [94, 0] for r in row["cases"])
            and worker["scope"]["horizon"] == "first_exit_group_syscall_entry"
            and row["retired_snapshot"]["preserved_bytes"] == 8168,
            "wrong worker-to-guest cut",
        )
        profiles[key] = {
            "service_sha256": row["elf_sha256"],
            "exit_syscall": [94, 0],
            "retired_interval_relative_to_close_sp": half,
        }
        checked_interval = half
    require(set(profiles) == {"framed", "original"}, "missing worker profile")
    img = Image(data)
    gate = dispatch(img)
    disconnect = detach(img)

    def checked(solver):
        return {
            "from_svc_classifier_to_do_exit_steps": syscall_to_exit(img, solver),
            "ordinary_mm_cases": [
                transfer(img, solver, last) for last in (False, True)
            ],
            "generic_vma_list_step": [
                vma_step(img, solver, more) for more in (False, True)
            ],
            "retired_range": range_for_stack(img, solver, checked_interval),
        }

    native = checked(SOLVER.Z3)
    require(native == checked(SOLVER.BITWUZLA), "native solvers disagree")
    names = [
        "sys_exit_group",
        "do_group_exit",
        "do_exit",
        "exit_mm_release",
        "mmput",
        "exit_mmap",
        "tlb_gather_mmu",
        "arch_tlb_gather_mmu",
        "unmap_vmas",
        "unmap_single_vma",
        "unmap_page_range",
    ]
    result = {
        "schema": "guest-worker-exit-mm-v1",
        "parents_sha256": PARENTS,
        "semantics_sha256": HELPERS,
        "article_sha256": {
            p: digest((HERE / p).read_bytes())
            for p in ("image.py", "cuts.py", "native.py", "check.py")
        },
        "profiles": profiles,
        "kernel_sha256": kernel,
        "kernel_git_blob": published["git_blob"],
        "kernel_bytes": len(data),
        "kernel_banner": data.split(b"Linux version ", 1)[1]
        .split(b" (", 1)[0]
        .decode(),
        "kallsyms_count": img.count,
        "kernel_link_base": hex(img.base),
        "link_time_symbols_as_image_offsets": {n: hex(img.symbol(n)) for n in names},
        "dispatch": gate,
        "detach": disconnect,
        "native_proof": native,
        "controls": negative_controls(img, checked_interval),
        "tools": packages,
        "solvers": ["Z3", "Bitwuzla"],
        "scope": {
            "kernel_receives_same_worker_svc": "deployment condition",
            "ordinary_64bit_el0_svc_and_no_syscall_work": True,
            "requires_reached_ordinary_mm_cut": True,
            "requires_same_current_task_after_kernel_helpers": True,
            "requires_valid_separated_native_objects_and_helper_frames": True,
            "sole_thread_no_prior_group_exit": True,
            "active_mm_agrees": True,
            "no_core_dump": True,
            "last_mm_user_required_for_unmap": True,
            "ordinary_mm_flags_and_no_locked_pages": True,
            "requires_stack_vma_in_same_mm": True,
            "requires_stable_finite_vma_list": True,
            "requires_return_of_intervening_helpers": True,
            "pte_removal_proved": False,
            "physical_erasure": False,
            "alternate_mappings_excluded": False,
            "deployed_kernel_selected": False,
            "physical_epoch_disposition_requires": "successful teardown and A-TEARDOWN",
        },
    }
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(
        "Both worker syscall cuts join the published guest kernel through the ordinary stack VMA's page-range unmap request."
    )


if __name__ == "__main__":
    main()
