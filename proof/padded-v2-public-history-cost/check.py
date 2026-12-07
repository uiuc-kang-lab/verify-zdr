"""Verify incremental original public history and execution costs."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
BASE = PROOF / "padded-v2-serial-dispatch-cost"
COMMON = PROOF / "padded-raw-common-simulator/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENT_SHA256 = "a926e940cc196b941eb3755ed1288ad3e0bc141a795e574c6485638b21132e2a"
STRICT = ["--no-cheating", "--compile"]
SOURCE = HERE / "public_history.rs"
SOURCES = (SOURCE,)
MODULE = "public_history"
CONTROLS = (
    ("append_projection", "discard_the_original_public_signal",
     "(r.signal,raw::event(r.public))", "(seq![],raw::event(r.public))"),
    ("accept", "lose_the_new_original_journal_row",
     "self.rows.push(r);", "let _discarded = r;"),
    ("physical_row", "confuse_interruption_with_eof",
     "demand::RawRow::Interrupted => RawReturn::Interrupted",
     "demand::RawRow::Interrupted => RawReturn::Eof"),
    ("indexed", "hide_the_first_original_row",
     "if at<rows.len() { Some(&rows[at]) } else { None }",
     "if 0<at && at<rows.len() { Some(&rows[at]) } else { None }"),
)


def check(work, boundary, roster, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("response_choice_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("response_choice_roster", rank["ROSTER_BUILD"])
    launcher = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](launcher)
    sha = rank["sha"]
    receipt = BASE / "evidence.json"
    if sha(receipt) != PARENT_SHA256:
        raise ValueError("changed verified original serial dispatch receipt")
    previous = json.loads(receipt.read_bytes())
    if previous["strict_flags"] != STRICT or previous["toolchain"] != toolchain:
        raise ValueError("unexpected original serial dispatch toolchain")
    pins = dict(previous["inputs_sha256"])
    exports = previous["exports_sha256"]
    for path in (receipt, HERE / "check.py", *SOURCES):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof dependency: {name}")
        for name, digest in exports.items():
            directory = boundary if "confined_boundary" in name else roster
            if sha(directory / name) != digest:
                raise ValueError(f"changed proof export: {name}")

    authenticate()
    with native.checkout_reads() as reads:
        lib, staged = runpy.run_path(str(COMMON))["stage"](work, vars(native))
    for path in {COMMON, RANK, REJECT, *staged, *reads}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified staged proof dependency: {path}")
    target = lib.with_name(MODULE + ".rs")
    shutil.copyfile(SOURCE, target)
    with lib.open("a") as out:
        out.write(f"pub mod {MODULE};\n")
    flags = rank["flags"](launcher, boundary, roster)
    if focus:
        flags[flags.index("--rlimit") + 1] = "3"
        method = [] if focus == "all" else ["--verify-function", focus]
        code, output = verifier.run([*flags, "--verify-only-module", MODULE,
                                     *method, "--multiple-errors", "8", lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    control_flags = list(flags)
    control_flags[control_flags.index("--rlimit") + 1] = "5"
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*control_flags, "--verify-only-module", MODULE, "--verify-function", function, lib],
               work, target, label, function, old, new)
        for function, label, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *STRICT, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "strict_flags": STRICT, "article_threads": 1,
            "rejected": rejected, "toolchain": toolchain, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", nargs="?", const="all")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-public-history-cost-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
