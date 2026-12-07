#!/usr/bin/env python3
"""Verify the actual monitor collector and its weighted receipt bound in one crate."""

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
MONITOR = HERE.parent / "incremental-signing-monitor"
PATTERN = HERE.parent / "signing-registry-pattern"
RUNNER = HERE.parent / "offer-qualification/check.py"
PINS = {
    "proof/incremental-signing-monitor/evidence.json": "5d89f29a052d175850a882f4f35997b705c5a8f5aca30aaa205ad0e50f455a84",
    "proof/signing-registry-pattern/evidence.json": "149ccd09b5b3d050ed609d4a2eb179482acd6401274a230122ebcbd6a8430095",
}
CONTROLS = (
    (
        "erase an alarm before capacity",
        "signing_capture",
        "collect",
        "end: End::Capacity, alarm, feedback,",
        "end: End::Capacity, alarm: false, feedback,",
    ),
    (
        "accept a fuel-limited clear prefix",
        "signing_capacity_bound",
        "sound",
        "c.reason() is SourceEnd && p==full",
        "c.reason() is Limit || (c.reason() is SourceEnd && p==full)",
    ),
    (
        "accept source exhaustion before tape end",
        "signing_capacity_bound",
        "sound",
        "c.reason() is SourceEnd && p==full",
        "c.reason() is SourceEnd",
    ),
    (
        "charge a discarded suffix twice",
        "signing_capacity_bound",
        "partition",
        "unresolved:old.unresolved+weight,",
        "unresolved:old.unresolved+2*weight,",
    ),
    (
        "omit unresolved tickets from the adaptive transfer",
        "signing_capacity_bound",
        "game_bound",
        "let base=c.other()*v+(q.alarm+q.unresolved)*m.total;",
        "let base=c.other()*v+q.alarm*m.total;",
    ),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(work):
    for path, digest in PINS.items():
        evidence = ROOT / path
        if sha(evidence) != digest:
            raise ValueError("different predecessor " + path)
        record = json.loads(evidence.read_bytes())
        for name, value in (record["inputs_sha256"] | record["parents_sha256"]).items():
            if sha(ROOT / name) != value:
                raise ValueError("different predecessor input " + name)
    lib = runpy.run_path(str(PATTERN / "check.py"))["stage"](work)
    common = json.loads((MONITOR / "evidence.json").read_bytes())[
        "staged_modules_sha256"
    ]
    for name, expected in common.items():
        if (
            name not in {"incremental_signing_monitor.rs", "lib.rs"}
            and sha(lib.with_name(name)) != expected
        ):
            raise ValueError("different common source " + name)
    if sha(MONITOR / "monitor.rs") != common["incremental_signing_monitor.rs"]:
        raise ValueError("different monitor source")
    for file, module in [
        (MONITOR / "monitor.rs", "incremental_signing_monitor"),
        (HERE / "capture.rs", "signing_capture"),
        (HERE / "bound.rs", "signing_capacity_bound"),
    ]:
        shutil.copyfile(file, lib.with_name(module + ".rs"))
        with lib.open("a") as out:
            out.write("\npub mod " + module + ";\n")
    return lib


def native(verus, rustc, work):
    parent = json.loads((MONITOR / "evidence.json").read_bytes())
    sysroot = Path(
        subprocess.check_output([rustc, "--print", "sysroot"], text=True).strip()
    )
    if (
        sha(sysroot / "bin/rustc") != parent["erased_tool_sha256"]["rustc"]
        or sha(verus.parent / "libvstd.rlib")
        != parent["erased_tool_sha256"]["vstd_rlib"]
    ):
        raise ValueError("different erased toolchain")
    lib = work / "fixture_lib.rs"
    registry = (HERE.parent / "receipt-owner-advantage/registry_law.rs").read_text()
    start = registry.index("pub enum Observation<K> {")
    end = registry.index("\n}", start) + 2
    lib.write_text(
        "pub mod receipt_registry_law { use vstd::prelude::*; verus! {\n"
        + registry[start:end]
        + "\n} }\npub mod incremental_signing_monitor;\npub mod signing_capture;\n"
    )
    for file, name in [
        (MONITOR / "monitor.rs", "incremental_signing_monitor.rs"),
        (HERE / "capture.rs", "signing_capture.rs"),
    ]:
        shutil.copyfile(file, work / name)
    args = [
        rustc,
        "--edition=2021",
        "-C",
        "opt-level=2",
        "-L",
        "dependency=" + str(work),
        "-L",
        "dependency=" + str(verus.parent),
    ]
    subprocess.run(
        [
            *args,
            "--crate-type",
            "lib",
            "--crate-name",
            "fixture",
            "--extern",
            "vstd=" + str(verus.parent / "libvstd.rlib"),
            "--out-dir",
            work,
            lib,
        ],
        check=True,
        cwd=work,
    )
    binary = work / "regression"
    subprocess.run(
        [
            *args,
            "--extern",
            "fixture=" + str(work / "libfixture.rlib"),
            "-o",
            binary,
            HERE / "vectors.rs",
        ],
        check=True,
        cwd=work,
    )
    result = json.loads(subprocess.check_output([binary], cwd=work, text=True))
    if result != {
        "source_weight": 4,
        "game_weight": 7,
        "witnessed": 2,
        "unresolved": 3,
        "unseen_losses": 2,
        "clear": 2,
        "repeated_discarded_checks": 8,
        "zero_weight_rows": 1,
        "weighted_upper": 20,
        "source_alarm_mass": 3,
        "scaled_pattern_excess": 6,
        "partial_overlap_credit": 14,
    }:
        raise ValueError("different occurrence or weighted regression " + repr(result))
    return result


def replay(verus, rustc, work):
    lib = stage(work)
    parent = json.loads((MONITOR / "evidence.json").read_bytes())
    for name, digest in parent["tools_sha256"].items():
        if sha(verus.parent / name) != digest:
            raise ValueError("different replay tool " + name)
    runner = runpy.run_path(str(RUNNER))
    flags = [
        verus,
        "--crate-type",
        "lib",
        "--num-threads",
        "1",
        "--rlimit",
        "60",
        "--triggers-mode",
        "silent",
    ]
    count = runner["strict"]([*flags, "--no-cheating", lib], work)
    regression = native(verus, rustc, work)
    controls = {}
    for title, module, fn, old, new in CONTROLS:
        p = lib.with_name(module + ".rs")
        code = p.read_text()
        p.write_text(runner["once"](code, old, new))
        try:
            status, log = runner["capture"](
                [
                    *flags,
                    "--verify-only-module",
                    module,
                    "--verify-function",
                    "*" + fn,
                    lib,
                ],
                work,
                ok=False,
            )
        finally:
            p.write_text(code)
        if (
            not status
            or not re.search(
                r"^error: (assertion failed|invariant not satisfied|precondition not satisfied|postcondition not satisfied)",
                log,
                re.M,
            )
            or module + ".rs:" not in log
            or re.search(r"error\[E|timed out|timeout|rlimit", log, re.I)
            or not re.search(
                r"verification results:: \d+ verified, [1-9]\d* errors?", log
            )
        ):
            raise ValueError("unexpected negative control " + title + "\n" + log)
        controls[title] = module + "::" + fn
    inputs = [
        RUNNER,
        MONITOR / "check.py",
        MONITOR / "monitor.rs",
        PATTERN / "check.py",
        PATTERN / "advantage.rs",
        *[p for p in HERE.iterdir() if p.suffix in {".py", ".rs", ".md"}],
    ]
    return dict(
        schema=1,
        parents_sha256=PINS,
        tools_sha256=parent["tools_sha256"],
        erased_tool_sha256=parent["erased_tool_sha256"],
        strict_verus_obligations=count,
        semantic_controls=controls,
        erased_regression=regression,
        inputs_sha256={str(p.relative_to(ROOT)): sha(p) for p in inputs},
        staged_modules_sha256={p.name: sha(p) for p in sorted(lib.parent.glob("*.rs"))},
        interface={
            "collector": "signing_capture::collect",
            "driver": "incremental_signing_monitor::drive",
            "event": "receipt_registry_law::Observation<Seq<u8>>",
            "loss": "receipt_registry_law::loses",
        },
        census={
            "decisions": ["Decision::Alarm", "Decision::Clear", "Decision::Unknown"],
            "stops": ["End::Capacity", "End::Limit", "End::SourceEnd"],
            "measure": "finite_oracle::weight",
            "charge": "witnessed + unresolved, once per tape",
            "clear": "SourceEnd, no witnessed alarm, same complete source trace",
            "missing_record_or_mismatched_prefix": "unresolved",
            "actual_alarm": "witnessed + late, late <= unresolved",
            "source_weight": "binding_experiment::score.total",
            "game_weight": "finite_oracle::weight(game)",
        },
        theorems=["sticky", "sound", "partition", "source_bound", "game_bound"],
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.getenv("ZDR_VERUS"))
    cli.add_argument("--rustc", type=Path, default=shutil.which("rustc"))
    args = cli.parse_args()
    if not args.verus or not args.rustc:
        cli.error("source scripts/env.sh or supply --verus and --rustc")
    with tempfile.TemporaryDirectory(prefix="signing-capacity-bound-") as tmp:
        print(
            json.dumps(
                replay(args.verus.resolve(), args.rustc.absolute(), Path(tmp)),
                indent=2,
                sort_keys=True,
            )
        )
