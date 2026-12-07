#!/usr/bin/env python3
"""Verify the pinned guest's zero-before-publication and non-global anonymous write-fault path."""

import argparse
import hashlib
import json
import sys
from importlib.metadata import version
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAGE = "proof/guest-worker-present-pte/evidence.json"
SWITCH = "proof/guest-worker-context-switch/evidence.json"
TRANSLATIONS = "proof/retired-frame-translations/evidence.json"
PARENTS = {
    PAGE: "8404c15f4dec467b0a7b577015cb83a7966d23de79b0a3cdd6b246832647c68d",
    SWITCH: "58b22bba4a3c14d88e4e66f2242b10b62ae0198a19a536e89d44efb38a5af6d9",
    TRANSLATIONS: "8b1aada3323ee754a9b4596941acc59d3f8b714d8b23c04c15bc9f21ba4631a1",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def controls(img, solver):
    from fault import TABLE, clear_iteration, fault, modified_protection
    from image import require
    from width import Counterexample

    def reject(name, pc, change, replay, message="counterexample"):
        original = img.at(pc)
        word = change(int.from_bytes(original.bytes, "little"))
        (img.code[pc],) = img.cs.disasm(word.to_bytes(4, "little"), pc)
        try:
            replay()
        except ValueError as error:
            require(message in str(error), f"different control failure {name}: {error}")
            return name
        finally:
            img.code[pc] = original
        raise ValueError("missed semantic control " + name)

    names = [
        reject(
            "clear_different_direct_page",
            0x147FE8,
            lambda w: (w & ~31) | 1,
            lambda: fault(img, solver, False),
        ),
        reject(
            "double_zero_stride",
            0x6FAF30,
            lambda w: w + (4 << 5),
            lambda: clear_iteration(img, solver, 4),
        ),
        reject(
            "omit_zva",
            0x6FAF38,
            lambda _: 0xD503201F,
            lambda: clear_iteration(img, solver, 4),
            "wrong zero-by-VA",
        ),
        reject(
            "remove_prepublication_barrier",
            0x148028,
            lambda _: 0xD503201F,
            lambda: fault(img, solver, False),
            "publication ordering barrier",
        ),
        reject(
            "publish_different_frame",
            0x148058,
            lambda w: w + (1 << 10),
            lambda: fault(img, solver, False),
        ),
        reject(
            "skip_occupied_slot_recheck",
            0x1480E4,
            lambda _: 0xD503201F,
            lambda: fault(img, solver, False, occupied=True),
        ),
        reject(
            "write_zero_instead_of_user_descriptor",
            0x147F14,
            lambda w: (w & ~31) | 31,
            lambda: fault(img, solver, False),
        ),
    ]
    saved = img.data
    data = bytearray(saved)
    data[TABLE + 3 * 8 + 1] ^= 8
    img.data = bytes(data)
    try:
        modified_protection(img, solver, 3)
    except Counterexample:
        names.append("global_instead_of_non_global_image_table_word")
    else:
        raise ValueError("missed protected table mutation")
    finally:
        img.data = saved
    return names


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--kernel", type=Path, required=True)
    p.add_argument("--source-root", type=Path, default=HERE.parents[1])
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    root = args.source_root.resolve()
    for name, pin in PARENTS.items():
        if digest(root / name) != pin:
            raise ValueError("different parent " + name)
    page = json.loads((root / PAGE).read_bytes())
    switch = json.loads((root / SWITCH).read_bytes())
    translations = json.loads((root / TRANSLATIONS).read_bytes())
    dependencies = dict(switch["semantics_sha256"])
    dependencies["proof/guest-worker-context-switch/switching.py"] = switch[
        "article_sha256"
    ]["switching.py"]
    for name, pin in dependencies.items():
        if digest(root / name) != pin:
            raise ValueError("different machine semantics " + name)
    sys.path[:0] = [
        str(root / "proof" / d)
        for d in (
            "guest-worker-context-switch",
            "guest-worker-present-pte",
            "guest-worker-exit-mm",
            "client-p384-order",
        )
    ]
    from image import Image, require
    from fault import (
        clear_iteration,
        exec_stack,
        fault,
        modified_protection,
        stack_protection_update,
    )
    from triton import SOLVER

    versions = {name: version(name) for name in ("capstone", "triton-library")}
    require(versions == page["tools"] == switch["tools"], "different numerical tools")
    kernel = digest(args.kernel)
    require(
        kernel
        == switch["kernel_sha256"]
        == page["kernel_sha256"]
        == translations["kernel_sha256"],
        "different kernel",
    )
    require(
        translations["parents_sha256"] == {k: PARENTS[k] for k in (SWITCH, PAGE)}
        and translations["scope"]["requires_no_stale_global_or_other_asid_alias"]
        and page["scope"]["present_pte_cleared"]
        and switch["profiles"] == page["profiles"],
        "different translation or resident-page scope",
    )
    img = Image(args.kernel.read_bytes())
    sites = {
        name: hex(img.symbol(name))
        for name in (
            "do_execveat_common.isra.13",
            "vm_get_page_prot",
            "vm_pgprot_modify",
            "vma_set_page_prot",
            "do_page_fault",
            "handle_mm_fault",
            "__handle_mm_fault",
            "alloc_pages_vma",
            "__cpu_clear_user_page",
            "clear_page",
            "page_add_new_anon_rmap",
        )
    }
    require(
        img.symbol("do_execveat_common.isra.13")
        <= 0x1A8FC4
        < img.symbol("do_execveat_common.isra.13") + 0x1000,
        "different exec range",
    )
    img.block(
        0x1B040,
        "stp x29, x30, [sp, #-0x10]!\nmov x29, sp\ncall clear_page\nldp x29, x30, [sp], #0x10\nret",
    )
    img.block(0x1A6F7C, "call mprotect_fixup")

    def checked(solver):
        return {
            "exec_stack": [exec_stack(img, solver, b) for b in (False, True)],
            "protection_table": [
                modified_protection(img, solver, i) for i in range(16)
            ],
            "stack_protection_changes": [
                stack_protection_update(img, solver, i, j)
                for i in (3, 7)
                for j in (3, 7)
            ],
            "clear_iterations": [clear_iteration(img, solver, i) for i in range(10)],
            "faults": [fault(img, solver, b) for b in (False, True)]
            + [
                fault(img, solver, False, occupied=True),
                fault(img, solver, False, allocation_failed=True),
            ],
        }

    native = checked(SOLVER.Z3)
    require(native == checked(SOLVER.BITWUZLA), "independent SMT solvers disagree")
    receipt = {
        "schema": "guest-worker-anonymous-pte-v1",
        "kernel_sha256": kernel,
        "parents_sha256": PARENTS,
        "profiles": page["profiles"],
        "article_sha256": {n: digest(HERE / n) for n in ("check.py", "fault.py")},
        "semantics_sha256": dependencies,
        "tools": versions,
        "solvers": ["Z3", "Bitwuzla"],
        "symbols": sites,
        "native": native,
        "negative_controls": controls(img, SOLVER.Z3),
        "scope": {
            "direct_guest_user_fault": True,
            "dc_zva_coverage_bytes": 4096,
            "architecture_block_exponents": [0, 9],
            "published_pte_non_global": True,
            "published_frame_matches_cleared_frame": True,
            "dmb_ishst_after_clear_before_publication": True,
            "requires_architectural_zva_effect": True,
            "requires_same_translation_source": True,
            "requires_no_intervening_writes": True,
            "requires_ordinary_private_anonymous_write_fault": True,
            "requires_allocator_normal_page_and_memcg_success": True,
            "requires_stable_kernel_objects_and_abi": True,
            "same_frame_reallocated_observed": False,
            "cow_copy_route_proved": False,
            "all_aliases_revoked": False,
            "remote_tlb_invalidation_proved": False,
            "dma_exclusion": False,
            "physical_erasure": False,
            "safe_reuse_proved": False,
            "deployed_kernel_selected": False,
        },
    }
    args.out.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(
        "The ordinary private anonymous write fault clears the allocated frame before publishing its non-global user PTE."
    )


if __name__ == "__main__":
    main()
