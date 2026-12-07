#!/usr/bin/env python3
"""Check the actual private-port return against the joint environment's reply channel."""

import argparse
import json
import os
import re
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NOISE = ROOT / "proof/noise-packets"
sys.path.insert(0, str(NOISE))
import check_ideal_port_events as events
from check_executable_observer import capture, sha, strict

ARTICLE = HERE / "joint_port_delivery.rs"
PREVIOUS = [NOISE / "ideal_port_events_evidence.json", HERE / "joint_environment_evidence.json"]
CONTROLS = {
    "hide_unmatched_from_client": ("deliver", "assert(returned(g,Some(p)).len()==1);\n            Some(p)", "assert(returned(g,Some(p)).len()==1);\n            None"),
    "suppress_authorized_result": ("deliver", "            }\n            Some(p)\n", "            }\n            None\n"),
    "attribute_record_to_another_port": ("deliver", "address:g.address()", "address:(0usize,0usize)"),
    "repeat_previous_ideal_completion": ("deliver", "after.len()==before.len()+1 && before.is_prefix_of(after)",
                                        "after.len()>0"),
}


def compile_dependencies(work, verus, event_receipt):
    boundary, scheduler = events.stage(work)
    for root, saved in [(boundary.parent, "staged_boundary"), (scheduler.parent, "staged_scheduler")]:
        actual = {str(f.relative_to(root)): sha(f) for f in root.rglob("*.rs")}
        if actual != event_receipt[saved]:
            raise ValueError("changed staged crate: " + saved)
    flags = [verus, "--crate-type", "lib", "--num-threads", "4", "--triggers-mode", "silent",
             "--out-dir", work, "-L", f"dependency={work}"]
    imports = []
    results = {}
    for name, path in [("confined_boundary", boundary), ("application_scheduler", scheduler),
                       ("joint_environment", HERE / "joint_environment.rs")]:
        library = work / (name + ".vir")
        needed = imports if name == "application_scheduler" else []
        results[name] = strict([*flags, "--crate-name", name, "--no-cheating", "--compile", "--export",
                                library, *needed, path], work)
        imports.extend(["--import", f"{name}={library}", "--extern", f"{name}={work}/lib{name}.rlib"])
    return [*flags, "--crate-name", "joint_port_delivery", *imports], results


def verify(work, verus):
    previous = [json.loads(p.read_text()) for p in PREVIOUS]
    for evidence in previous:
        for path, digest in evidence.get("inputs_sha256", evidence.get("input_sha256", {})).items():
            if sha(ROOT / path) != digest:
                raise ValueError("changed prerequisite: " + path)
        for name, digest in evidence["tools_sha256"].items():
            if sha(verus.parent / name) != digest:
                raise ValueError("changed tool: " + name)
    flags, counts = compile_dependencies(work, verus, previous[0])
    if (counts["application_scheduler"] != previous[0]["verified"]["scheduler"]
            or counts["confined_boundary"] != previous[0]["verified"]["boundary"]
            or counts["joint_environment"] != previous[1]["strict_joint_and_finite_law"]):
        raise ValueError("different prerequisite verification result")
    source = ARTICLE.read_text()
    counts["delivery_adapter"] = strict([*flags, "--no-cheating", ARTICLE], work)
    controls = {}
    for name, (function, old, new) in CONTROLS.items():
        if source.count(old) != 1 or old == new:
            raise ValueError("changed mutation site: " + name)
        mutant = work / ARTICLE.name
        mutant.write_text(source.replace(old, new))
        rc, log = capture([*flags, "--verify-root", "--verify-function", function, mutant], work, ok=False)
        error = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$", log, re.M)
        if (not rc or not error or not re.search(r"joint_port_delivery\.rs:\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
            raise ValueError(name + " did not fail semantically\n" + log)
        controls[name] = {"function": function, "diagnostic": error[1]}
    inputs = [ARTICLE, Path(__file__).resolve(), Path(events.__file__), *PREVIOUS]
    return {"schema": 1, "strict_counts": counts, "semantic_controls": controls,
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in inputs},
            "tools_sha256": previous[1]["tools_sha256"]}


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
