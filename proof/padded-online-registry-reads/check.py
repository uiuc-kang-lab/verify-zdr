"""Rebuild the online fragment reader and eager refinement against the enrolled registry."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-registry-reads/evidence.json"
STAGE = HERE / "stage.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
NATIVE = PROOF / "padded-cutoff-schedule/native.py"
MUTATIONS = [
    ("reuse_wrong_flight", "direct", "if k.phase==1{row.first}else{row.second}", "if k.phase==1{row.second}else{row.first}"),
    ("restart_application_cursor", "direct", "let out=book.fragment(k);", "let out=book.fragment(w::Read{offset:0,..k});"),
    ("ignore_ended_lane", "direct", " && !v.ended", ""),
    ("discard_host_observation", "drive", "hist=Ghost(hist@.push(w::result(k,Some(out))));", "hist=Ghost(hist@);"),
    ("treat_pending_as_phase_end", "generator_read", "g@.unwrap_or(r::Answer::Absent)",
     "g@.unwrap_or(r::Answer::Bytes(seq![],true))"),
]


def check(work):
    rank = runpy.run_path(str(RANK))
    native = runpy.run_path(str(NATIVE))
    driver = runpy.run_path(str(rank["BOUNDARY_CHECK"]))
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    identity = rank["tools_identity"](verus)
    pins = json.loads(PARENT.read_bytes())["inputs_sha256"]
    paths = [PARENT, STAGE, HERE / "check.py", HERE / "online.rs", RANK, NATIVE, rank["BOUNDARY_CHECK"],
             ROOT / "scripts/bootstrap.sh", rank["BOUNDARY_CHECK"].with_name("evidence.json"),
             PROOF / "padded-packet-submission/evidence.json", *sorted((ROOT / "tee/boundary/src").rglob("*.rs"))]
    for p in paths:
        pins.setdefault(str(p.relative_to(ROOT)), sha(p))

    def validate():
        if any(sha(ROOT / k) != v for k, v in pins.items()):
            raise ValueError("checkout differs from qualified sources")

    validate()
    boundary, boundary_count = driver["boundary"](work, verus)
    roster, closure = native["exports"](work, boundary, verus)
    with native["checkout_reads"]() as reads:
        lib, staged_paths = runpy.run_path(str(STAGE))["stage"](work, native)
    for p in [*staged_paths, *reads]:
        if p.is_file():
            pins.setdefault(str(p.relative_to(ROOT)), sha(p))
    for k, v in closure["inputs_sha256"].items():
        if pins.setdefault(k, v) != v:
            raise ValueError("native source mismatch")
    validate()
    flags = rank["flags"](verus, boundary, roster)
    total = driver["strict"]([*flags, "--no-cheating", "--compile", lib], work)
    target = lib.with_name("live_reads.rs")
    original = target.read_text()
    failures = []
    for label, function, before, after in MUTATIONS:
        if original.count(before) != 1:
            raise ValueError("mutation anchor: " + label)
        target.write_text(original.replace(before, after))
        code, output = driver["run"]([*flags, "--verify-only-module", "live_reads", "--verify-function", function, lib], work)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied[^\n]*)",
                          output, re.M)
        if (code != 1 or not error or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
                or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M)):
            raise ValueError(label + "\n" + output[-5000:])
        failures.append({"change": label, "function": function, "rejection": error[1]})
    target.write_text(original)
    validate()
    return {"verified": {"boundary": boundary_count, **closure["verified"],
                         "eager_registry_reader": total}, "inputs_sha256": pins, "semantic_controls": failures,
            "staged_sha256": {str(p.relative_to(lib.parent)): sha(p) for p in sorted(lib.parent.rglob("*.rs"))},
            "strict_flags": ["--no-cheating", "--compile"], "toolchain": identity}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
