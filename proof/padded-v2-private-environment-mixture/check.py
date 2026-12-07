"""Verify the original installed simulator under randomized private environment tapes."""
import argparse
import json
import os
import re
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
BASE = PROOF / "padded-v2-public-response-choice"
COMMON = PROOF / "padded-raw-common-simulator/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENT_SHA256 = "4f73775576ef00c1bb6615f67fef28f3cac778f4e636b266446e26af2735e667"
STRICT = ["--no-cheating", "--compile"]
SOURCE = HERE / "mixture.rs"
PREDECESSOR = BASE / "response_choice.rs"
DIRECTED = HERE / "directed.rs"
PRICE = PROOF / "padded-v2-private-environment-pricing"
PRICE_SOURCES = (PRICE / "compute.py", PRICE / "test_compute.py")
FRACTIONS = PROOF / "padded-v2-middle-vote-intervals"
FRACTIONS_RECEIPT = FRACTIONS / "evidence.json"
FRACTIONS_SHA256 = "9525fce1b6022dcef9cfa16772ceeb588874908e391036014773dc46c8899acb"
MODULES = {
    "response_choice": PREDECESSOR, "mixture": SOURCE, "directed": DIRECTED,
    "bridge": PROOF / "padded-v2-response-continuation/bridge.rs",
    "intervals": FRACTIONS / "intervals.rs", "completed": FRACTIONS / "completed.rs",
    "middle_application": FRACTIONS / "application.rs",
}
CONTROLS = (
    ("mixture", "replace_original_public_host_choice", "original_host",
     "common::connect(a,trial.0,bind(fixed.private,tape),trial.1.setup.service)",
     "common::connect(common::Program { host: |seed,h,t| (crate::raw_history::Choice::Original(crate::timed::Action::Halt), (a.host)(seed,h,t).1), ..a },trial.0,bind(fixed.private,tape),trial.1.setup.service)"),
    ("mixture", "drop_last_joint_block", "flatten_sum",
     "flatten(blocks.drop_last())+label(blocks.last())", "flatten(blocks.drop_last())"),
    ("mixture", "ignore_original_private_weights", "independent_seed",
     "(r.0,e.1*r.1)", "(r.0,r.1)"),
    ("directed", "renormalize_only_selected_outer_tapes", "original_weight",
     "weight:row.1, real:", "weight:if row.1 == 0 { 0 } else { 1 }, real:"),
)


def check(work, boundary, roster, focus, module):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("response_choice_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("response_choice_roster", rank["ROSTER_BUILD"])
    launcher = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](launcher)
    sha = rank["sha"]
    receipt = BASE / "evidence.json"
    if sha(receipt) != PARENT_SHA256:
        raise ValueError("changed verified original public response choice receipt")
    previous = json.loads(receipt.read_bytes())
    if previous["strict_flags"] != STRICT or previous["toolchain"] != toolchain:
        raise ValueError("unexpected original public response choice toolchain")
    pins = dict(previous["inputs_sha256"])
    exports = previous["exports_sha256"]
    for path in (receipt, HERE / "check.py", SOURCE, DIRECTED, *PRICE_SOURCES):
        pins[str(path.relative_to(ROOT))] = sha(path)

    if sha(FRACTIONS_RECEIPT) != FRACTIONS_SHA256:
        raise ValueError("changed strict directed ballot receipt")
    fractions = json.loads(FRACTIONS_RECEIPT.read_bytes())
    if fractions["strict_flags"] != STRICT or fractions["toolchain"] != toolchain:
        raise ValueError("unexpected directed ballot toolchain")
    pins[str(FRACTIONS_RECEIPT.relative_to(ROOT))] = FRACTIONS_SHA256
    for module_name in ("bridge", "intervals", "completed", "middle_application"):
        relative = str(MODULES[module_name].relative_to(ROOT))
        digest = fractions["inputs_sha256"][relative]
        if pins.setdefault(relative,digest) != digest:
            raise ValueError(f"conflicting proof input: {relative}")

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
    for path in {COMMON, RANK, REJECT, PREDECESSOR, *staged, *reads}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified staged proof dependency: {path}")
    with lib.open("a") as out:
        for module_name, source in MODULES.items():
            shutil.copyfile(source, lib.with_name(module_name + ".rs"))
            out.write(f"pub mod {module_name};\n")
    flags = rank["flags"](launcher, boundary, roster)
    if focus:
        flags[flags.index("--rlimit") + 1] = "3"
        method = [] if focus == "all" else ["--verify-function", focus]
        code, output = verifier.run([*flags, "--verify-only-module", module,
                                     *method, "--multiple-errors", "8", lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    tests = subprocess.run(
        [sys.executable, "-B", "-m", "unittest", "discover", "-s", str(PRICE)],
        cwd=ROOT, text=True, capture_output=True, timeout=60,
    )
    pricing_count = re.search(r"^Ran (\d+) tests? ", tests.stderr, re.M)
    if tests.returncode or not pricing_count or int(pricing_count[1]) == 0:
        raise ValueError(tests.stderr or "no private environment pricing tests ran")
    control_flags = list(flags)
    control_flags[control_flags.index("--rlimit") + 1] = "5"
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*control_flags, "--verify-only-module", name, "--verify-function", function, lib],
               work, lib.with_name(name + ".rs"), label, function, old, new)
        for name, label, function, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *STRICT, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "strict_flags": STRICT, "article_threads": 1,
            "rejected": rejected, "pricing_tests": int(pricing_count[1]), "toolchain": toolchain, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", nargs="?", const="all")
    parser.add_argument("--focus-module", choices=("mixture", "directed"), default="mixture")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-private-environment-mixture-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus, args.focus_module)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
