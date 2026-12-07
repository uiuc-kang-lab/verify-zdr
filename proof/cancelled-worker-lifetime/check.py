#!/usr/bin/env python3
"""Bind the close-entry snapshot, execute the linked cancellation path, and check its footprint."""

import argparse
import hashlib
import itertools
import json
import subprocess
import sys
from importlib.metadata import version
from pathlib import Path

HERE = Path(__file__).resolve().parent
CANCEL = "proof/worker-cancellation/evidence.json"
CLOSE = "proof/worker-lifetime-continuation/evidence.json"
RESET = "proof/decoder-return-lifetime/evidence.json"
SUPERVISOR = "proof/machine/lifecycle/receipt.json"
PARENTS = {
    SUPERVISOR: "eda0e21ed91290c9bc506e1e89fa58273541ac0bb395fff8f152aa1045c7a3da",
    CANCEL: "07eb426a0bf7894908f2912cd7f8d4cd7c76228bccd7099191554a0e89b970b9",
    CLOSE: "45442adc37b7bc022508f843a43addd81aae09678ef4d95f29873d56d2bfd294",
    RESET: "5e4f89ae198a8ddcd569101a7a05607f6832855e6886572728f07623936143eb",
}
SEMANTICS = {
    "proof/model-decoder/transition.py": "14dea7a1332609f0c2ebebee9474d0a0e9f6bcd9dd99638f2be0a757272d5c7a",
    "proof/model-decoder/kv_lifetime_machine.py": "077bbaaafd658f88d603eb25d8d93c11af7b4f3f8df5868c3cf0b41b2c263b71",
    "proof/client-p384-order/binding.py": "28b0a36af8a2f8296ab25373414f4bcfe3f058fd0655c1704cf58cc55d66c01b",
    "proof/client-p384-order/width.py": "e781ac51109ffb1a57f7c4e6c71fe56972784154218ab0360dcee16d574d91b5",
    "proof/worker-cancellation/machine.py": "b806c24ec7bbb9ec89d17049483b40f3ba9abe19b254b7b8264286b984bab733",
}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def rejected_controls(image):
    from path import reach
    from triton import SOLVER
    from width import Counterexample

    def reject(name, pc, word, error, diagnostic):
        original = image.code[pc]
        image.code[pc] = word.to_bytes(4, "little")
        try:
            reach(image, SOLVER.Z3, 0xB0D448, False, False)
        except error as exc:
            if diagnostic not in str(exc):
                raise
            return name
        else:
            raise ValueError("semantic mutation unexpectedly passed: " + name)
        finally:
            image.code[pc] = original

    return [
        reject(
            "wrong_exit_status", 0xB8E354, 0x52800020, Counterexample, "counterexample"
        ),
        reject(
            "wrong_mask_length", 0xB89FB4, 0xD2800203, Counterexample, "counterexample"
        ),
        reject(
            "omit_fini_array_walk",
            0xB86910,
            0xD503201F,
            ValueError,
            "missing lifecycle step",
        ),
        reject(
            "lost_store_exclusive_retry",
            0xB8E264,
            0xD503201F,
            ValueError,
            "exclusive retry operands",
        ),
    ]


def checked_profile(name, filename, parents, z3):
    from path import Elf, reach, require
    from preservation import check
    from triton import SOLVER

    raw = filename.read_bytes()
    sha = digest(raw)
    image = Elf(raw)
    reset = parents[RESET]["images"][name]
    close = parents[CLOSE]["profiles"][name]
    [cancel] = [r for r in parents[CANCEL]["images"] if r["elf_sha256"] == sha]
    require(
        sha == reset["elf_sha256"] == close["service_sha256"],
        "different worker executable",
    )
    controller = parents[SUPERVISOR]
    exit_function = controller["each_image"]["symbols"]["_Exit"]
    require(
        controller["elf_sha256"][name] == sha
        and int(exit_function["pc"], 16) == 0xB86920
        and digest(image.bytes(0xB86920, exit_function["size"]))
        == exit_function["sha256"]
        and "reaped" in controller["each_image"]["fixtures"]["cases"],
        "supervisor has a different worker exit or reap cut",
    )
    previous = cancel["common_native_result"]
    require(
        previous["pending_close"]["socket_close_syscalls"] == 0
        and previous["last_thread"]["request_status"] == 0,
        "different cancellation case",
    )
    interval = reset["retired_session_sp_interval"]
    require(
        interval == [-11016, -2848]
        and parents[CLOSE]["scope"]["horizon"] == "before_connected_close",
        "different retirement interval or snapshot horizon",
    )
    sites = sorted(int(a["before_connected_close"], 16) for a in reset["arms"].values())
    require(sites == [0xB0D414, 0xB0D448], "missing connected-close site")
    cases = []
    for site, fini, locks in itertools.product(sites, (False, True), (False, True)):
        row = reach(image, SOLVER.Z3, site, fini, locks)
        require(
            row == reach(image, SOLVER.BITWUZLA, site, fini, locks),
            "native solver disagreement",
        )
        cases.append(row)
    require(
        all(
            row["tested_bootstrap_thread_pointer"]
            == previous["fresh_thread"]["thread_pointer"]
            for row in cases
        ),
        "different native TLS bootstrap object",
    )
    summary = check(z3, cases, image, interval)
    require(
        summary["nearest_stack_clearance"] == 2496
        and summary["deepest_stack_byte_access"] == -352,
        "different native clearance",
    )
    receipt = {}
    for page, branches in close["pages"].items():
        receipt[page] = {}
        for reason, earlier in branches.items():
            lo, hi = earlier["preserved_worker_relative_interval"]
            require(
                interval[0] == lo - 0x880 < hi - 0x880 <= interval[1]
                and hi - lo == earlier["receipt_snapshot_bytes_preserved"],
                "different linked receipt snapshot",
            )
            receipt[page][reason] = [hi - lo, earlier["previous_zero_bytes_preserved"]]
    return {
        "elf_sha256": sha,
        "cases": cases,
        "retired_snapshot": summary,
        "receipt_decision_equality_and_known_zeros": receipt,
        "controls": rejected_controls(image),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-root", type=Path, default=HERE.parents[1])
    p.add_argument("--original", required=True, type=Path)
    p.add_argument("--framed", required=True, type=Path)
    p.add_argument("--z3", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    args = p.parse_args()
    root = args.source_root.resolve()
    for relative, expected in (PARENTS | SEMANTICS).items():
        if digest((root / relative).read_bytes()) != expected:
            raise ValueError("different proof input " + relative)
    for relative in (
        "proof/model-decoder",
        "proof/client-p384-order",
        "proof/worker-cancellation",
    ):
        sys.path.insert(0, str(root / relative))
    packages = {dep: version(dep) for dep in ("triton-library", "capstone")}
    packages["z3"] = subprocess.check_output([args.z3, "--version"], text=True).strip()
    if packages != {
        "triton-library": "1.0.0rc4",
        "capstone": "5.0.6",
        "z3": "Z3 version 4.16.0 - 64 bit",
    }:
        raise ValueError("different binary semantics or solver")
    parents = {r: json.loads((root / r).read_bytes()) for r in PARENTS}
    profiles = {
        n: checked_profile(n, getattr(args, n), parents, args.z3)
        for n in ("original", "framed")
    }
    result = {
        "schema": "cancelled-worker-lifetime-v1",
        "parents_sha256": PARENTS,
        "semantics_sha256": SEMANTICS,
        "article_sha256": {
            s: digest((HERE / s).read_bytes())
            for s in ("path.py", "preservation.py", "check.py")
        },
        "profiles": profiles,
        "tools": packages,
        "scope": {
            "from": "connected_close_call_after_reset_and_workspace_drop",
            "horizon": "first_exit_group_syscall_entry",
            "arbitrary_stdio_horizon": "entrance_to___stdio_exit",
            "enabled_pending_at_connected_close": True,
            "active_aio_count_zero": True,
            "sole_thread_empty_cleanup_and_clean_tsd": True,
            "uncontended_runtime_locks": True,
            "no_asynchronous_signal_handler_or_interfering_writes": True,
            "exit_horizon_requires_quiescent_linked_stdio": True,
            "finite_exclusive_failures_per_eventual_store": True,
            "stack_separate_from_tls_and_image": True,
            "nonaliasing_active_tls_and_static_fields": True,
            "ordinary_linux_signal_syscall_abi": True,
            "ordinary_receipt_failure_may_request_exit_zero": True,
            "asserts_cancellation_will_arise": False,
            "kernel_disposal_observed": False,
            "supervisor_exact_child_reap_requires": "A-WAIT and worker termination",
            "supervisor_after_exact_reap": "POWER_OFF and permanent park on return",
            "physical_epoch_disposition_requires": "successful teardown and A-TEARDOWN",
            "physical_erasure": False,
            "restart_or_mapping_reuse_observed": False,
        },
    }
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(
        "Both original services retain all 8,168 close-entry bytes to conditional cancellation exit_group(0)."
    )


if __name__ == "__main__":
    main()
