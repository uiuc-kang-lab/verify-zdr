"""Verify an executable singleton cache for original common simulator dispatch."""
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
BASE = PROOF / "padded-v2-threshold-prefix"
COMMON = PROOF / "padded-raw-common-simulator/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENT_SHA256 = "9edfa3c5b712e3e9a47480f6e6dc3b4ffa0d0148ea132e683f14a3c2f230b81c"
STRICT = ["--no-cheating", "--compile"]
SOURCE = HERE / "dispatch.rs"
SOURCES = (SOURCE,)
MODULE = "serial_dispatch"
CONTROLS = (
    ("choose", "let_a_response_precede_the_request",
     "sender::Flow::Response => self.request_spent && !self.response_spent,",
     "sender::Flow::Response => !self.response_spent,"),
    ("commit", "forget_to_spend_the_response_slot",
     "sender::Flow::Response => { self.response_spent = true; },",
     "sender::Flow::Response => {},"),
    ("choose", "prefer_an_honest_mark_over_a_corrupt_mark",
     "else if self.marked_corrupt { Decision::Ordinary }\n                else if self.marked_honest { Decision::Honest }",
     "else if self.marked_honest { Decision::Honest }\n                else if self.marked_corrupt { Decision::Ordinary }"),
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
        raise ValueError("changed verified original causal source receipt")
    previous = json.loads(receipt.read_bytes())
    if previous["strict_flags"] != STRICT or previous["toolchain"] != toolchain:
        raise ValueError("unexpected original causal source toolchain")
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
    with tempfile.TemporaryDirectory(prefix="padded-v2-serial-dispatch-cost-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
