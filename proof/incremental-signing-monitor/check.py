#!/usr/bin/env python3
"""Verify the online monitor against the release-source registry and run erased tests."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = ROOT / "proof/receipt-owner-advantage"
PARENT_SHA = "7bf1b71ca176dbe237dae592823929c302c8f6aba8add20bbd26f9cfc7aa067e"
MODULE = "incremental_signing_monitor"
CONTROLS = (
    (
        "omit the actual verification answer",
        "step",
        "answer==Some(true) && enrolled && !signed",
        "enrolled && !signed",
    ),
    ("drop the shutdown latch", "step", "self.full=true;", "self.full=false;"),
    (
        "treat a different signing input as present",
        "search",
        "if matched {signed=true;}",
        "if same {signed=true;}",
    ),
    (
        "omit byte cost on first difference",
        "equals",
        "return (false,i+1);",
        "return (false,i);",
    ),
    (
        "swap the retained key/message boundary",
        "append",
        "Slot{sign,start:at,split,end}",
        "Slot{sign,start:at,split:at,end}",
    ),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(work):
    path = PARENT / "evidence.json"
    if sha(path) != PARENT_SHA:
        raise ValueError("different receipt-owner advantage proof")
    parent = json.loads(path.read_bytes())
    for file, expected in (parent["inputs_sha256"] | parent["parents_sha256"]).items():
        if sha(ROOT / file) != expected:
            raise ValueError("different parent input " + file)
    lib = runpy.run_path(str(PARENT / "check.py"))["stage"](work)
    for file, expected in parent["staged_modules_sha256"].items():
        if sha(lib.with_name(file)) != expected:
            raise ValueError("different staged predecessor " + file)
    shutil.copyfile(HERE / "monitor.rs", lib.with_name(MODULE + ".rs"))
    with lib.open("a") as out:
        out.write("\npub mod " + MODULE + ";\n")
    return lib


def native(verus, rustc, work):
    flags = [
        rustc,
        "--edition=2021",
        "-C",
        "opt-level=2",
        "-L",
        "dependency=" + str(verus.parent),
        "-L",
        "dependency=" + str(work),
    ]
    subprocess.run(
        [
            *flags,
            "--crate-name",
            MODULE,
            "--crate-type",
            "lib",
            "--extern",
            "vstd=" + str(verus.parent / "libvstd.rlib"),
            "--out-dir",
            work,
            HERE / "monitor.rs",
        ],
        cwd=work,
        check=True,
    )
    runner = work / "vectors"
    subprocess.run(
        [
            *flags,
            "--extern",
            MODULE + "=" + str(work / ("lib" + MODULE + ".rlib")),
            "-o",
            runner,
            HERE / "vectors.rs",
        ],
        cwd=work,
        check=True,
    )
    output = subprocess.check_output([runner], cwd=work, text=True).strip()
    expected = "streams=50001 prefixes=200007 adaptive_runs=4 slot_bytes=32"
    if output != expected:
        raise ValueError("different erased coverage or slot layout " + output)
    return output


def replay(verus, rustc, work):
    sysroot = Path(
        subprocess.check_output([rustc, "--print", "sysroot"], text=True).strip()
    )
    rustc_sha = sha(sysroot / "bin/rustc")
    vstd_sha = sha(verus.parent / "libvstd.rlib")
    if (
        rustc_sha != "5073422953727c9427a76b7fce03aa9404da46315e5a1e4965389512a41e8db0"
        or vstd_sha
        != "9a429a0f60ef6cbf459217d30f79a8b34be946cae6870c485f47d1ac4d387d2b"
    ):
        raise ValueError("different erased Rust toolchain")
    parent = json.loads((PARENT / "evidence.json").read_bytes())
    for name, value in parent["tools_sha256"].items():
        if sha(verus.parent / name) != value:
            raise ValueError("different verifier " + name)
    offer = runpy.run_path(str(ROOT / "proof/offer-qualification/check.py"))
    lib = stage(work)
    args = [
        verus,
        "--crate-type",
        "lib",
        "--num-threads",
        "1",
        "--triggers-mode",
        "silent",
        "--rlimit",
        "60",
    ]
    count = offer["strict"]([*args, "--no-cheating", lib], work)
    tested = native(verus, rustc, work)
    file = lib.with_name(MODULE + ".rs")
    source = file.read_text()
    controls = {}
    for label, fn, old, new in CONTROLS:
        file.write_text(offer["once"](source, old, new))
        try:
            status, log = offer["capture"](
                [
                    *args,
                    "--verify-only-module",
                    MODULE,
                    "--verify-function",
                    "*" + fn,
                    lib,
                ],
                work,
                ok=False,
            )
        finally:
            file.write_text(source)
        if (
            not status
            or not re.search(
                r"^error: (assertion failed|invariant not satisfied at (?:entry|end) of loop(?: body)?|postcondition not satisfied|precondition not satisfied|possible arithmetic underflow/overflow)",
                log,
                re.M,
            )
            or MODULE + ".rs:" not in log
            or not re.search(r"verification results:: \d+ verified, 1 errors?", log)
            or re.search(r"timed out|timeout|rlimit|error\[E", log, re.I)
        ):
            raise ValueError("unexpected semantic control " + label + "\n" + log)
        controls[label] = fn
    inputs = [
        HERE / "check.py",
        HERE / "README.md",
        HERE / "monitor.rs",
        HERE / "vectors.rs",
        PARENT / "check.py",
        PARENT / "registry_law.rs",
    ]
    return dict(
        schema=1,
        interface={
            "constructor": "incremental_signing_monitor::Monitor::new",
            "event_step": "incremental_signing_monitor::Monitor::step",
            "adaptive_driver": "incremental_signing_monitor::drive",
            "source": "incremental_signing_monitor::Source::pull",
        },
        registry_observation={
            "type": "receipt_registry_law::Observation<Seq<u8>>",
            "prefix_state": "receipt_registry_law::monitored",
            "loss": "receipt_registry_law::loses",
        },
        capacity={
            "outcome": "Outcome::Capacity",
            "driver_exit": "End::Capacity",
            "state": "terminal; last admitted tables and byte counts preserved; no final loss verdict",
            "sufficient_budget": "demand charges each enrollment key and each signing key plus message, including repeats",
        },
        feedback={
            "pull_argument": "Option<bool>",
            "verify": "Some(actual verifier answer)",
            "enroll_or_sign": "None",
            "initial_or_resumed": "caller-supplied feedback; use None initially and previous Run.feedback on resume",
        },
        resource_bounds={
            "storage": "caller-supplied slots and byte slice; no heap allocation inside monitor",
            "per_attempt": "one probe per occupied slot; at most one byte-pair comparison per occupied byte",
            "whole_run": "total copies equal increase in occupied bytes; total probes and byte-pair comparisons bounded by attempted steps times respective limits",
            "excluded": "source, key normalization, signature verification, transport and machine cycles",
        },
        parents_sha256={str((PARENT / "evidence.json").relative_to(ROOT)): PARENT_SHA},
        inputs_sha256={str(p.relative_to(ROOT)): sha(p) for p in inputs},
        tools_sha256=parent["tools_sha256"],
        staged_modules_sha256={p.name: sha(p) for p in sorted(lib.parent.glob("*.rs"))},
        strict_verus_obligations=count,
        erased_runtime=tested,
        erased_tool_sha256=dict(rustc=rustc_sha, vstd_rlib=vstd_sha),
        erased_rustc_version=subprocess.check_output(
            [rustc, "--version"], text=True
        ).strip(),
        semantic_controls=controls,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    cli.add_argument("--rustc", type=Path, default=shutil.which("rustc"))
    args = cli.parse_args()
    if not args.verus or not args.rustc:
        cli.error("source scripts/env.sh or supply --verus and --rustc")
    with tempfile.TemporaryDirectory(prefix="incremental-signing-monitor-") as temp:
        # The workspace rustup proxy chooses the pinned compiler by its argv name.
        print(
            json.dumps(
                replay(args.verus.resolve(), args.rustc.absolute(), Path(temp)),
                indent=2,
                sort_keys=True,
            )
        )
