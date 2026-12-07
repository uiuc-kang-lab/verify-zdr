#!/usr/bin/env python3
"""Replay the selected TLS and cancellation proof without running a service or issuing syscalls."""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from hashlib import sha256
from importlib.metadata import version
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = ROOT / "proof/application-lifetime-refinement"
sys.path[:0] = [
    str(ROOT / "proof/model-decoder"),
    str(ROOT / "proof/client-p384-order"),
]
from check_decoder import IMAGES, integration
from kv_lifetime_machine import decoded, require
from machine import Image
from proofs import (
    cancellation_decision,
    exclusive_retry,
    fresh,
    last_thread,
    pending_close,
    post_fork,
)
from triton import SOLVER

PRIOR = ROOT / "proof/ideal-attestation/stopped_public_observer.rs"
PARENT_SHA = "ecc4a76a9845c1041669ad49457c2209ff76459df1efed77bc656081005066da"


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def decode_at(raw, pc):
    ins = decoded(raw, pc)[pc]
    return (ins.mnemonic, ins.op_str)


def selected(elf, receipt):
    data = elf.read_bytes()
    h = sha256(data).hexdigest()
    require(h in IMAGES, "unrecognized selected service executable")
    parent = next(x for x in receipt["images"] if x["elf_sha256"] == h)
    image = Image(data, integration)
    require(
        image.inventory["close"]["sha256"] == parent["symbols"]["close"],
        "different musl close",
    )
    # Bind the numeric ordinary-application process result to the actual controller
    # EOR and the parent's independently verified session result and complete image.
    code = integration.native.elf._linked_data(data, 0xB0BFD0, 8, 5)
    require(
        decode_at(code[:4], 0xB0BFD0) == ("bl", "#0xb0ca58")
        and decode_at(code[4:], 0xB0BFD4) == ("eor", "w0, w0, #1"),
        "wrong controller session/return",
    )
    normal_status = (
        parent["post_service_ordinary_paths"]["success"]["ordinary_status"] ^ 1
    )
    require(
        decode_at(integration.native.elf._linked_data(data, 0xB862F0, 4, 5), 0xB862F0)
        == ("bl", "#0xb865cc"),
        "TLS initialization is not called by linked libc",
    )
    # Direct pending-word writer inventory gives a concrete reason why early
    # initialization or fork separation alone cannot prove preserved state.
    writer = 0xB8DF98
    require(
        decode_at(image.code[writer], writer) == ("str", "w0, [x19, #0x2c]")
        and decode_at(image.code[writer - 4], writer - 4) == ("mov", "w0, #1"),
        "changed pending-field writer",
    )
    res = {}
    for name, engine in [("z3", SOLVER.Z3), ("bitwuzla", SOLVER.BITWUZLA)]:
        res[name] = {
            "fresh_thread": fresh(image, engine),
            "child_fork": [
                post_fork(image, engine, locked, True) for locked in (False, True)
            ],
            "pending_close": pending_close(image, engine),
            "cancel_resolution": [
                cancellation_decision(image, engine, enabled, async_flag)
                for enabled in (True, False)
                for async_flag in (False, True)
            ],
            "last_thread": last_thread(image, engine, 2),
            "failed_exclusive_store_retry_instructions": exclusive_retry(image, engine),
        }
    require(res["z3"] == res["bitwuzla"], "solver runs disagree")
    return {
        "elf_sha256": h,
        "linked": image.inventory,
        "solvers": list(res),
        "common_native_result": res["z3"],
        "application_success_status": normal_status,
        "elf_phdr_sha256": sha256(image.header_bytes).hexdigest(),
        "pending_writer_in_linked_libc": hex(writer),
        "parent_stream_branches": [
            parent["post_service_ordinary_paths"][k]["ordinary_guard_paths"]
            for k in ("success", "error")
        ],
    }


def verify(verus, images):
    normal = {r["application_success_status"] for r in images}
    cancel = {
        r["common_native_result"]["last_thread"]["request_status"] for r in images
    }
    require(len(normal) == len(cancel) == 1, "differing profile statuses")
    generated = f"pub const NORMAL_STATUS:i32={normal.pop()};\npub const CANCEL_STATUS:i32={cancel.pop()};\n"
    sources = [PRIOR, PARENT / "observer.rs", HERE / "observer.rs"]
    text = (
        "use vstd::prelude::*;\n"
        + "verus! {\n"
        + generated
        + "}\n"
        + "\n".join(p.read_text() for p in sources)
    )
    with tempfile.TemporaryDirectory() as t:
        p = Path(t) / "cancellation.rs"

        def check(s, target=None):
            p.write_text(s)
            cmd = [
                str(verus),
                "--num-threads",
                "1",
                "--triggers-mode",
                "silent",
                "--crate-type",
                "lib",
                "--crate-name",
                "cancel",
                "--out-dir",
                t,
            ]
            if target is None:
                cmd += ["--no-cheating"]
            else:
                cmd += [
                    "--verify-only-module",
                    "cancellation_prefix",
                    "--verify-function",
                    "*" + target,
                ]
            return subprocess.run(
                [*cmd, str(p)],
                cwd=t,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                check=False,
            )

        yes = check(text)
        require(yes.returncode == 0, yes.stdout[-4000:])
        count = re.search(
            r"verification results:: (\d+) verified, 0 errors", yes.stdout
        )
        require(count is not None, "missing positive observer verification")
        controls = {}
        for label, target, a, b in [
            (
                "zero status guarantees completed close",
                "shared_zero_status",
                "assert(NORMAL_STATUS==CANCEL_STATUS);",
                "assert(close_returned(Route::LastThread));",
            ),
            (
                "published status implies peer EOF",
                "status_only",
                "ensures !refined(cookie,key,r,seq![status::<E>(id,rc)]).terminal,",
                "ensures refined(cookie,key,r,seq![status::<E>(id,rc)]).terminal,",
            ),
        ]:
            require(text.count(a) == 1, "ambiguous false observer claim")
            no = check(text.replace(a, b), target)
            diag = re.search(
                r"^error: (postcondition not satisfied|assertion failed)$",
                no.stdout,
                re.MULTILINE,
            )
            require(
                no.returncode != 0
                and diag is not None
                and re.search(r"\d+ verified, 1 errors?", no.stdout),
                no.stdout[-2500:],
            )
            controls[label] = diag.group(1)
    return {
        "strict_verus_verified": int(count.group(1)),
        "false_propositions": controls,
        "native_status_source": generated.strip(),
    }


def main():
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("--elf", action="append", type=Path, required=True)
    cmd.add_argument("--verus", type=Path, required=True)
    args = cmd.parse_args()
    p = PARENT / "evidence.json"
    require(digest(p) == PARENT_SHA, "changed ordinary-path qualification")
    parent = json.loads(p.read_text())
    for path, h in parent["source_sha256"].items():
        require(digest(ROOT / path) == h, "changed parent source " + path)
    rows = [selected(e, parent) for e in args.elf]
    require(
        sorted(r["elf_sha256"] for r in rows) == sorted(IMAGES),
        "need both selected ELFs",
    )
    files = [
        HERE / "machine.py",
        HERE / "proofs.py",
        HERE / "check.py",
        HERE / "observer.rs",
        PRIOR,
        PARENT / "observer.rs",
        ROOT / "proof/client-p384-order/binding.py",
        ROOT / "proof/client-p384-order/width.py",
        ROOT / "proof/model-decoder/kv_lifetime_machine.py",
        ROOT / "proof/model-decoder/check_decoder.py",
        ROOT / "proof/native-wipe/elf.py",
        ROOT / "proof/machine/check.py",
    ]
    print(
        json.dumps(
            {
                "schema": 1,
                "images": rows,
                "observer": verify(args.verus, rows),
                "parent_evidence_sha256": PARENT_SHA,
                "source_sha256": {str(f.relative_to(ROOT)): digest(f) for f in files},
                "tools": {
                    "triton-library": version("triton-library"),
                    "capstone": version("capstone"),
                    "verus": subprocess.check_output(
                        [str(args.verus), "--version"], text=True
                    ).strip(),
                },
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
