"""Rebuild the terminal ticket and registry return correspondence."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENTS = [PROOF / d / "evidence.json" for d in ("padded-outstanding-read","padded-online-registry-reads")]
STAGE = HERE / "stage.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
NATIVE = PROOF / "padded-cutoff-schedule/native.py"
MUTATIONS = [
    ("wrong_poll_socket", "poll", "let event=table.poll(k);", "let event=table.poll(w::Read{socket:k.socket^1,..k});"),
    ("reset_registry_offset", "poll", "let _reply=live::direct(book,k);", "let _reply=live::direct(book,w::Read{offset:0,..k});"),
    ("admit_premature_short_return", "agrees", "b.len()==t.key.budget || t.key.offset+b.len()==t.frame.len()", "true"),
    ("pin_service_on_client_read", "snapshot", "reader:(ids.backend)(table.seats()[i].device()),frame:",
     "reader:(ids.service)(book.sockets()[i].1),frame:"),
]


def check(work):
    rank = runpy.run_path(str(RANK))
    native = runpy.run_path(str(NATIVE))
    driver = runpy.run_path(str(rank["BOUNDARY_CHECK"]))
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    identity = rank["tools_identity"](verus)
    pins = {}
    for receipt in PARENTS:
        for name, digest in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError("parent source mismatch: " + name)
    paths = [*PARENTS, STAGE, HERE / "check.py", HERE / "terminal.rs", RANK, NATIVE, rank["BOUNDARY_CHECK"],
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
    target = lib.with_name("terminal.rs")
    original = target.read_text()
    failures = []
    for label, function, before, after in MUTATIONS:
        if original.count(before) != 1:
            raise ValueError("mutation anchor: " + label)
        target.write_text(original.replace(before, after))
        code, output = driver["run"]([*flags, "--verify-only-module", "terminal", "--verify-function", function, lib], work)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied[^\n]*)",
                          output, re.M)
        if (code != 1 or not error or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
                or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M)):
            raise ValueError(label + "\n" + output[-5000:])
        failures.append({"change": label, "function": function, "rejection": error[1]})
    target.write_text(original)
    validate()
    return {"verified": {"boundary": boundary_count, **closure["verified"],
                         "terminal_registry": total}, "inputs_sha256": pins, "semantic_controls": failures,
            "staged_sha256": {str(p.relative_to(lib.parent)): sha(p) for p in sorted(lib.parent.rglob("*.rs"))},
            "strict_flags": ["--no-cheating", "--compile"], "toolchain": identity}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
