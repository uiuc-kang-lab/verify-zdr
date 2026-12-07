"""Verify a threshold-independent prefix through the first original public response route."""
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
BASE = PROOF / "padded-v2-response-risk"
COMMON = PROOF / "padded-raw-common-simulator/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENT_SHA256 = "79e063cbdd77c0a4d25906bacabd5e35aad4016b61ffdfa33c46e8c70873040f"
STRICT = ["--no-cheating", "--compile"]
SOURCE = HERE / "prefix.rs"
SOURCES = (PROOF / "padded-v2-public-response-choice/response_choice.rs",
           BASE / "risk.rs", BASE / "thresholds.rs", BASE / "marginals.rs", SOURCE)
CONTROLS = (
    ("prefix", "original_setup", "change_the_original_carried_word",
     "risk::Run { limit, ..run }", "risk::Run { limit, word:0, ..run }"),
    ("prefix", "frontier_shape", "skip_the_first_public_routed_cut",
     "if fuel == 0 || routed(run,at).is_some() || stopped::<D,_,_>(run,at) { seq![at] }",
     "if fuel == 0 || stopped::<D,_,_>(run,at) { seq![at] }"),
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
    with lib.open("a") as out:
        for source in SOURCES:
            shutil.copyfile(source, lib.with_name(source.name))
            out.write(f"pub mod {source.stem};\n")
    flags = rank["flags"](launcher, boundary, roster)
    if focus:
        flags[flags.index("--rlimit") + 1] = "3"
        method = [] if focus == "all" else ["--verify-function", focus]
        code, output = verifier.run([*flags, "--verify-only-module", SOURCE.stem,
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
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-threshold-prefix-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
