"""Verify weighted risk bounds for the original first padded response cut."""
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
BASE = PROOF / "padded-v2-public-response-choice"
COMMON = PROOF / "padded-raw-common-simulator/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENT_SHA256 = "4f73775576ef00c1bb6615f67fef28f3cac778f4e636b266446e26af2735e667"
STRICT = ["--no-cheating", "--compile"]
SOURCES = (BASE / "response_choice.rs", HERE / "risk.rs", HERE / "thresholds.rs")
CONTROLS = (
    ("risk", "unknown_keeps_unit", "omit_unknown_original_weight",
     "workers::value(class is Unknown)", "0nat"),
    ("risk", "no_advance_on_disagreement", "advance_past_an_early_original_discrepancy",
     "    !control_mismatch && same_successor\n", "    same_successor\n"),
    ("thresholds", "finite_sweep", "omit_successor_threshold_boundary",
     "let next = words.last() as int + 1;", "let next = words.last() as int;"),
)


def check(work, boundary, roster, focus, module="risk"):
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
    marginal = HERE / "marginals.rs"
    sources = (*SOURCES, marginal) if focus is None or module == marginal.stem else SOURCES
    pins = dict(previous["inputs_sha256"])
    exports = previous["exports_sha256"]
    for path in (receipt, HERE / "check.py", *sources):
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
    with lib.open("a") as out:
        for source in sources:
            shutil.copyfile(source, lib.with_name(source.name))
            out.write(f"pub mod {source.stem};\n")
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
            "rejected": rejected, "toolchain": toolchain, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", nargs="?", const="all")
    parser.add_argument("--focus-module", choices=("risk", "thresholds", "marginals"), default="risk")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-response-risk-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus, args.focus_module)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
