#!/usr/bin/env python3
"""Verify the adaptive joint environment, its two recipient channels and its finite loss bound."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DRIVER = HERE / "joint_environment.rs"
ROUTING = HERE / "joint_routing.rs"
LAW = ROOT / "tee/boundary/src/finite_oracle.rs"
BASELINE = HERE / "continuation-evidence.json"
MUTATIONS = [
    ("expose_private_delivery_count", DRIVER, "host_prefix_equal",
     "(row.signal, row.public)", "(row.signal.push(row.private.len() as u8), row.public)"),
    ("suppress_functionality_answer", DRIVER, "simulator_inputs",
     "((f,m), visible, delivered)", "((f,m), visible, Seq::empty())"),
    ("ignore_private_disagreement", DRIVER, "exact_first",
     "else if x.private!=y.private", "else if false"),
    ("omit_private_mass", DRIVER, "joint_bound",
     "x<=y+net+client && y<=x+net+client", "x<=y+net && y<=x+net+client"),
    ("omit_public_mass", DRIVER, "joint_bound",
     "x<=y+net+client && y<=x+net+client", "x<=y+net+client && y<=x+client"),
    ("lose_actual_ticket_weight", DRIVER, "weighted_push",
     "project(rows.last().0),rows.last().1", "project(rows.last().0),1nat"),
    ("ignore_recipient_in_followup", DRIVER, "later_public_disclosure",
     "h[0].private[0].address==(0usize,0usize)", "true"),
    ("drop_private_agreement", ROUTING, "joint_routing::private_requires_local_failure",
     "x.1==y.1 ==> x.2==y.2 &&", "x.1==y.1 ==>"),
    ("charge_no_local_failure", ROUTING, "joint_routing::routed_environment_bound",
     "x<=y+net+lost && y<=x+net+lost", "x<=y+net && y<=x+net+lost"),
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(verus, work):
    previous = json.loads(BASELINE.read_text())
    tools = {name: digest(verus.parent / name) for name in previous["tools_sha256"]}
    if tools != previous["tools_sha256"] or digest(LAW) != previous["inputs_sha256"][str(LAW.relative_to(ROOT))]:
        raise ValueError("toolchain or finite law differs from the protected continuation proof")
    inputs = (DRIVER, ROUTING, LAW, Path(__file__).resolve(), BASELINE)
    for path in (DRIVER, ROUTING, LAW):
        destination = work / path.relative_to(ROOT)
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, destination)
    staged = work / DRIVER.relative_to(ROOT)
    flags = [verus, "--crate-type", "lib", "--num-threads", "2", "--triggers-mode", "silent", "--out-dir", work]

    def run(*args):
        result = subprocess.run([*flags, *args, staged], cwd=work, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, timeout=300)
        return result.returncode, result.stdout

    status, log = run("--no-cheating")
    good = re.search(r"^verification results:: (\d+) verified, 0 errors$", log, re.M)
    if status or not good or "partial verification" in log:
        raise ValueError("full strict proof failed\n" + log)
    rejected = {}
    for name, path, function, old, new in MUTATIONS:
        original = path.read_text()
        if original.count(old) != 1:
            raise ValueError("mutation site changed: " + name)
        changed = work / path.relative_to(ROOT)
        changed.write_text(original.replace(old, new))
        if "::" in function:
            module, selected = function.rsplit("::", 1)
            status, log = run("--verify-only-module", module, "--verify-function", selected)
        else:
            status, log = run("--verify-root", "--verify-function", function)
        changed.write_text(original)
        failure = re.search(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied)$", log, re.M)
        if (not status or not failure or not re.search(r"joint_(environment|routing)\.rs:\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
            raise ValueError(name + " did not fail semantically\n" + log)
        rejected[name] = {"theorem": function, "diagnostic": failure[1]}
    return {
        "schema": 1,
        "inputs_sha256": {str(p.relative_to(ROOT)): digest(p) for p in inputs},
        "tools_sha256": tools, "strict_joint_and_finite_law": int(good[1]),
        "semantic_mutations": rejected,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS", ROOT / ".tools/verus/verus-x86-linux/verus"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = verify(args.verus.resolve(), Path(tmp))
    report = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if args.output:
        args.output.write_text(report)
    else:
        print(report, end="")


if __name__ == "__main__":
    main()
