#!/usr/bin/env python3
"""Compose the joint environment with a single black-box challenge-bit driver."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "proof/noise-packets"))
from check_executable_observer import capture, sha, strict

GAME = HERE / "joint_game.rs"
PREVIOUS = HERE / "joint_environment_evidence.json"
BOUNDARY = ROOT / "tee/boundary/src/lib.rs"
CONTROLS = {
    "duplicate_every_oracle_query": ("oracle_budget", "seq![(q,reply)]+queries(", "seq![(q,reply),(q,reply)]+queries("),
    "omit_left_coupling": ("computational_environment_bound", "loss(deployed,l,left)+eps+loss(ideal,r,right)", "eps+loss(ideal,r,right)"),
    "omit_right_coupling": ("computational_environment_bound", "loss(deployed,l,left)+eps+loss(ideal,r,right)", "loss(deployed,l,left)+eps"),
    "omit_game_advantage": ("computational_environment_bound", "loss(deployed,l,left)+eps+loss(ideal,r,right)", "loss(deployed,l,left)+loss(ideal,r,right)"),
    "drop_reverse_guess_bound": ("computational_environment_bound", "&&& guess(y,x,mass)<=guess(x,y,mass)+2*eps", "&&& true"),
    "use_one_oracle_for_both_arms": ("computational_environment_bound", "let y=accepts(driver(prepare,finish,oracle_ideal),common);",
                                    "let y=accepts(driver(prepare,finish,oracle_real),common);"),
    "omit_right_joint_marginal": ("computational_environment_bound", "identical_law(pushforward(right,|p| rtrial(p)),common),", "true,"),
}


def verify(work, verus):
    prev = json.loads(PREVIOUS.read_text())
    for name, expected in prev["tools_sha256"].items():
        if sha(verus.parent / name) != expected:
            raise ValueError("different tool: " + name)
    for name, expected in prev["inputs_sha256"].items():
        if sha(ROOT / name) != expected:
            raise ValueError("different predecessor input: " + name)
    flags = [verus, "--crate-type", "lib", "--num-threads", "4", "--triggers-mode", "silent", "--out-dir", work]
    boundary = strict([*flags, "--no-cheating", "--compile", "--export", work / "boundary.vir",
                       "--crate-name", "confined_boundary", BOUNDARY], work)
    args = [*flags, "--import", f"confined_boundary={work}/boundary.vir",
            "--extern", f"confined_boundary={work}/libconfined_boundary.rlib", "--crate-name", "joint_game"]
    count = strict([*args, "--no-cheating", GAME], work)
    for src in [GAME, HERE / "joint_environment.rs", HERE / "joint_routing.rs", ROOT / "tee/boundary/src/finite_oracle.rs"]:
        dst = work / src.relative_to(ROOT)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
    staged = work / GAME.relative_to(ROOT)
    source = GAME.read_text()
    rejected = {}
    for name, (function, old, new) in CONTROLS.items():
        if source.count(old) != 1:
            raise ValueError("changed mutation site: " + name)
        staged.write_text(source.replace(old, new))
        code, log = capture([*args, "--verify-only-module", "shared_bit", "--verify-function", function, staged], work, ok=False)
        failure = re.search(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied)$", log, re.M)
        if (not code or not failure or not re.search(r"joint_game\.rs:\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
            raise ValueError(name + " did not fail semantically\n" + log)
        rejected[name] = {"function": function, "diagnostic": failure[1]}
    inputs = [Path(__file__).resolve(), GAME, PREVIOUS, ROOT / "proof/noise-packets/check_executable_observer.py"]
    inputs.extend(sorted(BOUNDARY.parent.rglob("*.rs")))
    return {"schema": 1, "strict_boundary": boundary, "strict_combined_article": count,
            "semantic_controls": rejected, "tools_sha256": prev["tools_sha256"],
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in inputs}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS", ROOT / ".tools/verus/verus-x86-linux/verus"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        report = verify(Path(tmp), args.verus.resolve())
    result = json.dumps(report, sort_keys=True, indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
