#!/usr/bin/env python3
"""Verify one scheduler containing the public ciphertext filter and the real enrolled endpoints."""

import argparse
import json
import os
from pathlib import Path
import re
import tempfile

import check_live_record_origin as live
import check_public_origin as public
from check_executable_observer import capture, sha, strict

HERE, ROOT = live.HERE, live.ROOT
ARTICLE = HERE / "live_public_origin.rs"
PREREQUISITES = [HERE / "public_origin_evidence.json", HERE / "live_record_origin_evidence.json"]
CONTROLS = {
    "ignore_current_wire": ("public_prefix_suffices",
        "public_origin::public_input(left[i].0,left[i].1)==public_origin::public_input(right[i].0,right[i].1),", "true,"),
    "hide_public_verdict": ("SharedConversations::public_receive_origin",
        "self.scheduler.as_ref().unwrap().observed_origin(index)", "None"),
    "treat_every_local_send_as_faithful": ("SharedConversations::classify_enrolled_open",
        "exact && faithful_live_send::<X>(key,s) ==> o.record==s.named", "exact ==> o.record==s.named"),
    "treat_duplicate_emissions_as_a_foreign_open": ("SharedConversations::classify_enrolled_open",
        "!exact && !alias ==> different_accepted::<X>(key,s,o)", "!exact ==> different_accepted::<X>(key,s,o)"),
    "ignore_order_and_public_address": ("SharedConversations::classify_enrolled_open",
        "&&& addressed_live(entry.addr().0,entry.addr().1,request,s,o) ==> {", "&&& true ==> {"),
}


def stage(work):
    boundary, scheduler = live.stage(work)
    public.extend(scheduler)
    with scheduler.open("a") as dest:
        dest.write("\n" + ARTICLE.read_text())
    return boundary, scheduler


def verify(work, verus):
    reports = [json.loads(p.read_text()) for p in PREREQUISITES]
    for report in reports:
        hashes = report.get("inputs_sha256") or report.get("input_sha256")
        if not hashes or any(sha(ROOT / n) != v for n, v in hashes.items()):
            raise ValueError("changed predecessor source")
        if any(sha(verus.parent / n) != v for n, v in report["tools_sha256"].items()):
            raise ValueError("different verifier toolchain")
    boundary, scheduler = stage(work)
    flags = [verus, "--crate-type", "lib", "--num-threads", "4", "--triggers-mode", "silent", "--out-dir", work]
    nb = strict([*flags, "--no-cheating", "--compile", "--crate-name", "confined_boundary",
                 "--export", work / "boundary.vir", boundary], work)
    flags.extend(["--crate-name", "joined_scheduler", "--import", f"confined_boundary={work}/boundary.vir",
                  "--extern", f"confined_boundary={work}/libconfined_boundary.rlib"])
    ns = strict([*flags, "--no-cheating", scheduler], work)
    original = scheduler.read_text()
    results = {}
    for control, (function, old, new) in CONTROLS.items():
        if original.count(old) != 1:
            raise ValueError("mutation site changed: " + control)
        try:
            scheduler.write_text(original.replace(old, new))
            code, log = capture([*flags, "--verify-root", "--verify-function", function, scheduler], work, ok=False)
        finally:
            scheduler.write_text(original)
        failure = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$", log, re.M)
        if (not code or not failure or not re.search(r"application_scheduler\.rs:\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
            raise ValueError(control + " did not fail semantically\n" + log)
        results[control] = {"function": function, "diagnostic": failure[1]}
    inputs = [ARTICLE, *PREREQUISITES, Path(__file__).resolve(), Path(public.__file__), Path(live.__file__)]
    return {"strict_boundary": nb, "strict_joined_scheduler": ns, "semantic_controls": results,
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in inputs},
            "tools_sha256": reports[0]["tools_sha256"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS", ROOT / ".tools/verus/verus-x86-linux/verus"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        evidence = verify(Path(tmp), args.verus.resolve())
    result = json.dumps(evidence, sort_keys=True, indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
