"""Verify joint weighted remainder credit after a matched original response."""
import argparse
import json
import os
from pathlib import Path
import runpy
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
BASE = PROOF / "padded-v2-response-risk"
COMMON = PROOF / "padded-raw-common-simulator/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENT_SHA256 = "79e063cbdd77c0a4d25906bacabd5e35aad4016b61ffdfa33c46e8c70873040f"
STRICT = ["--no-cheating", "--compile"]
SOURCE = HERE / "continuation.rs"
BRIDGE = HERE / "bridge.rs"
PRICING = PROOF / "padded-v2-response-continuation-pricing"
PRICING_SOURCES = (PRICING / "price.py", PRICING / "test_price.py")
SOURCES = (
    PROOF / "padded-v2-public-response-choice/response_choice.rs",
    BASE / "risk.rs", BASE / "thresholds.rs", BASE / "marginals.rs", SOURCE, BRIDGE,
)
CONTROLS = (
    ("continuation", "charge_eligibility", "waive_uncredited_matching_suffix",
     "workers::value(eligible && !credit)", "0nat"),
    ("continuation", "charge_eligibility", "charge_rows_outside_matching_suffix",
     "workers::value(eligible && !credit)", "workers::value(!credit)"),
    ("continuation", "preserves_budget", "skip_original_successor_budget",
     "(fuel-cut-1) as nat", "0nat"),
    ("bridge", "one", "omit_reviewed_to_alternate_transfer",
     "a+b+c < 1real { a+b+c }", "a+b+c < 1real { a+c }"),
)


def check(work, boundary, roster, focus, focus_module):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("response_choice_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("response_choice_roster", rank["ROSTER_BUILD"])
    launcher = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](launcher)
    sha = rank["sha"]
    receipt = BASE / "evidence.json"
    if sha(receipt) != PARENT_SHA256:
        raise ValueError("changed verified original response risk receipt")
    previous = json.loads(receipt.read_bytes())
    if previous["strict_flags"] != STRICT or previous["toolchain"] != toolchain:
        raise ValueError("unexpected original response risk toolchain")
    pins = dict(previous["inputs_sha256"])
    exports = previous["exports_sha256"]
    for path in (receipt, HERE / "check.py", SOURCE, BRIDGE, *PRICING_SOURCES):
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
    for path in {COMMON, RANK, REJECT, *SOURCES[:-2], *staged, *reads}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified staged proof dependency: {path}")
    with lib.open("a") as out:
        for source in SOURCES:
            shutil.copyfile(source, lib.with_name(source.name))
            out.write(f"pub mod {source.stem};\n")
    flags = rank["flags"](launcher, boundary, roster)
    if focus:
        flags[flags.index("--rlimit") + 1] = "3"
        method = [] if focus == "all" else ["--verify-function", focus]
        code, output = verifier.run([*flags, "--verify-only-module", focus_module,
                                     *method, "--multiple-errors", "8", lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    tests = subprocess.run(
        [sys.executable, "-B", "-m", "unittest", "discover", "-s", str(PRICING)],
        cwd=ROOT, text=True, capture_output=True, timeout=60, check=True,
    )
    pricing_tests = int(re.search(r"^Ran (\d+) tests? ", tests.stderr, re.M)[1])
    if pricing_tests == 0:
        raise ValueError("no response continuation pricing tests ran")
    control_flags = list(flags)
    control_flags[control_flags.index("--rlimit") + 1] = "5"
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*control_flags, "--verify-only-module", module, "--verify-function", function, lib],
               work, lib.with_name(module + ".rs"), label, function, old, new)
        for module, function, label, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *STRICT, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "strict_flags": STRICT, "article_threads": 1,
            "rejected": rejected, "pricing_tests": pricing_tests, "toolchain": toolchain, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", nargs="?", const="all")
    parser.add_argument("--focus-module", choices=("continuation", "bridge"), default="continuation")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-response-continuation-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus, args.focus_module)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
