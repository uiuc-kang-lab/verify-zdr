"""Replay the selected terminal packet driver with a substituted full-journal test."""

import argparse
import json
from pathlib import Path
import runpy
import shutil
import tempfile


HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
ARM = PROOF / "padded-v2-optional-ticket-arm/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
PROMPT = PROOF / "padded-prompt-acceptance/check.py"
TERMINAL = PROOF / "padded-v2-serial-prepending-terminal/evidence.json"
TERMINAL_SHA256 = "cc2f5387d9b0035ca0520bf1ea8b47a66eee7fe4840e5f13aafa427d6361b5ca"
VIEWS = PROOF / "padded-v2-terminal-view-bound"
VIEWS_SHA256 = 'c6456f0828c60b26e62e0377dbc83d63d7dedf9c70545510c6be8c2be4720470'
BALLOTS = PROOF / "padded-v2-same-row-ballot-bound"
BALLOTS_SHA256 = "715647c6fa5dd92da57b6b1c0df39c5b803a933154bdfc9c07c7a6a114a37001"
STRICT = ["--no-cheating", "--compile"]
CONTROLS = (
    ("substitution", "timing_session.rs", "timed_motion", "let_final_test_control_a_live_choice",
     "| if coherent(s) {\n            (underlying",
     "| if coherent(s) && (p.test)(p.native.tape,s.journal) {\n            (underlying"),
    ("substitution", "substitution.rs", "original_experiment", "ignore_the_replacement_terminal_test",
     "timed::Setup { test, ..p }", "p"),
    ("covered_absence", "covered_absence.rs", "retest_coverage", "accept_an_unqualified_replacement_absence_ballot",
     "reached::agrees_on_reached_absences(silent::world(table,new.policy,tape),model,history,\n"
     "            host::stop(new.policy,tape),replacement,|h| (new.test)(tape,h),depth),",
     "true,"),
    ("packet_views", "packet_views.rs", "row", "drop_full_journal_disagreement",
     "if a == b { 0 } else { 1 }", "if a == b { 0 } else { 0 }"),
)


def check(work, boundary, roster, focus):
    arm = runpy.run_path(str(ARM))
    lib, flags, pins, exports, identity, verifier, authenticate = arm["stage"](work, boundary, roster)
    sha = runpy.run_path(str(RANK))["sha"]

    def pin(path, expected=None):
        key = str(path.relative_to(ROOT))
        digest = sha(path)
        if (expected is not None and digest != expected) or pins.setdefault(key, digest) != digest:
            raise ValueError(f"changed staged input: {key}")

    pin(TERMINAL, TERMINAL_SHA256)
    previous = json.loads(TERMINAL.read_bytes())
    if (previous["strict_flags"] != STRICT or previous["verified_joined_graph"] <= 0
            or previous["toolchain"] != identity or previous["exports_sha256"] != exports):
        raise ValueError("unexpected original terminal driver receipt")
    for key, digest in previous["inputs_sha256"].items():
        if pins.setdefault(key, digest) != digest:
            raise ValueError(f"conflicting original driver input: {key}")
    pin(HERE / "check.py")
    modules = ["substitution"]
    if not focus or focus == "covered_absence":
        absence = VIEWS / "absence.rs"
        receipt = VIEWS / "evidence.json"
        pin(receipt, VIEWS_SHA256)
        original = json.loads(receipt.read_bytes())
        pin(absence, original["inputs_sha256"][str(absence.relative_to(ROOT))])
        if (original["strict_flags"] != STRICT or original["verified"] <= 0
                or original["toolchain"] != identity):
            raise ValueError("unexpected reached-absence receipt")
        source = absence.read_bytes()
        start = b"pub open spec fn agrees_on_reached_absences"
        end = b"proof fn equal_sums"
        if source.count(start) != 1 or source.count(end) != 1:
            raise ValueError("changed exact reached-absence fragment")
        body = source[source.index(start):source.index(end)]
        lib.with_name("reached.rs").write_bytes(
            b"use crate::adaptive_law as law;\nuse vstd::prelude::*;\nverus! {\n" + body + b"}\n"
        )
        with lib.open("a") as output:
            output.write("pub mod reached;\n")
        modules.append("covered_absence")
    if not focus or focus == "packet_views":
        receipt = BALLOTS / "evidence.json"
        pin(receipt, BALLOTS_SHA256)
        original = json.loads(receipt.read_bytes())
        if (original["strict_flags"] != STRICT or original["verified_joined_graph"] <= 0
                or original["toolchain"] != identity or original["exports_sha256"] != exports):
            raise ValueError("unexpected original same-row ballot receipt")
        source = BALLOTS / "ballots.rs"
        pin(source, original["inputs_sha256"][str(source.relative_to(ROOT))])
        shutil.copyfile(source, lib.with_name(source.name))
        with lib.with_name("hybrid.rs").open("a") as output:
            output.write('\n#[path = "ballots.rs"] pub mod ballots;\n')
        modules.append("packet_views")
    for name in modules:
        path = HERE / (name + ".rs")
        pin(path)
        shutil.copyfile(path, lib.with_name(path.name))
    with lib.open("a") as output:
        output.writelines(f"pub mod {name};\n" for name in modules)
    authenticate()
    if focus:
        code, output = verifier.run([*flags, "--verify-only-module", focus, lib], work)
        if code:
            raise ValueError(output[-19000:])
        authenticate()
        return output.strip()
    reject = runpy.run_path(str(PROMPT))["require_rejection"]
    rejected = [
        reject(verifier, [*flags, "--verify-only-module", module, "--verify-function", method, lib],
               work, lib.with_name(path), label, method, before, after)
        for module, path, method, label, before, after in CONTROLS
    ]
    count = verifier.strict([*flags, *STRICT, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "strict_flags": STRICT, "article_threads": 1,
            "rejected": rejected, "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", choices=("substitution", "covered_absence", "packet_views"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-terminal-test-substitution-") as temp:
        result = check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
