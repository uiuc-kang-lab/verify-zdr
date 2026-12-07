"""Compose the eager application and bounded raw-tape law on fresh native imports."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law/check.py"
EAGER = PROOF / "padded-eager-simulator/check.py"
NATIVE = PROOF / "padded-cutoff-schedule/native.py"
BOUNDARY = PROOF / "padded-vm2-interruption-proof/check.py"

MUTATIONS = [
    ("charge_only_real_failure_accepts", "failure_bound", "|t:Tape|f(t)!=g0(t)", "|t:Tape|f(t) && !g0(t)"),
    ("count_successes_as_failed_witnesses", "failure_bound", "if !ok && f(t)", "if f(t)"),
    ("waive_failed_tape_disagreement", "application", "+k*disagreement\n", "+0nat\n"),
]


def stage(work, eager, rank, native):
    lib, paths = eager["stage"](work, native)
    # Keep eager's full population, application and game modules. Import the
    # exact generic rank modules already verified in the sampled-law crate.
    with tempfile.TemporaryDirectory(dir=work) as scratch:
        staged = Path(scratch)
        rank["stage"](staged)
        with lib.open("a") as file:
            file.write("pub use confined_boundary::{challenge_sampling,noise_encoding};\n")
            for name in ("sampler", "wide", "linux", "rank", "factor", "joint_law"):
                shutil.copyfile(staged / f"{name}.rs", lib.with_name(f"{name}.rs"))
                file.write(f"pub mod {name};\n")
            file.write("pub mod retry;\n")
    shutil.copyfile(HERE / "retry.rs", lib.with_name("retry.rs"))
    return lib, [*paths, *rank["SOURCES"], RANK, EAGER, NATIVE, BOUNDARY, RANK.with_name("law.rs"),
                 HERE / "retry.rs", Path(__file__).resolve()]


def mutations(driver, flags, lib, work):
    path = lib.with_name("retry.rs")
    original = path.read_text()
    failures = []
    for name, target, old, new in MUTATIONS:
        if original.count(old) != 1:
            raise ValueError(f"mutation anchor changed: {name}")
        path.write_text(original.replace(old, new))
        try:
            code, output = driver["run"]([*flags, "--verify-only-module", "retry", "--verify-function", target, lib], work)
        finally:
            path.write_text(original)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", output, re.M)
        if (code != 1 or not error or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
                or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M)):
            raise ValueError(name + "\n" + output[-7000:])
        failures.append({"change": name, "target": target, "error": error[1]})
    return failures


def check(work, focus, function):
    rank = runpy.run_path(str(RANK))
    eager = runpy.run_path(str(EAGER))
    native = runpy.run_path(str(NATIVE))
    driver = runpy.run_path(str(BOUNDARY))
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    if focus:
        boundary, roster = [path.resolve() for path in focus]
    else:
        identity = rank["tools_identity"](verus)
        boundary, count = driver["boundary"](work, verus)
        roster, closure = native["exports"](work, boundary, verus)
    with native["checkout_reads"]() as reads:
        lib, paths = stage(work, eager, rank, native)
    flags = rank["flags"](verus, boundary, roster)
    if focus:
        flags += ["--verify-only-module", "retry"]
        if function:
            flags += ["--verify-function", function]
        code, output = driver["run"]([*flags, lib], work)
        tally = re.search(r"^verification results:: ([1-9]\d*) verified, 0 errors\b", output, re.M)
        if code or not tally:
            raise ValueError(output[-10000:])
        return {"focused_verified": int(tally[1])}
    paths.extend(p for p in reads if p.is_file())
    paths.extend((ROOT / "tee/boundary/src").rglob("*.rs"))
    pins = {**closure["inputs_sha256"], **{str(p.relative_to(ROOT)): sha(p) for p in paths}}
    tally = driver["strict"]([*flags, "--no-cheating", "--compile", lib], work)
    failures = mutations(driver, flags, lib, work)
    if any(sha(ROOT / p) != h for p, h in pins.items()):
        raise ValueError("input changed during verification")
    return {"verified": {"boundary": count, **closure["verified"], "retry_application_crate": tally},
            "strict_flags": ["--no-cheating", "--compile"], "inputs_sha256": pins,
            "staged_roster_sha256": closure["staged_rust_sha256"], "semantic_controls": failures, "toolchain": identity,
            "fresh_exports_sha256": {**closure["exports_sha256"],
                                     **{name: sha(boundary / name) for name in ("confined_boundary.vir", "libconfined_boundary.rlib")}}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", type=Path, nargs=2, metavar=("BOUNDARY", "ROSTER"))
    parser.add_argument("--function", help="select one function with --focus")
    args = parser.parse_args()
    if args.function and not args.focus:
        parser.error("--function requires --focus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp), args.focus, args.function), sort_keys=True, indent=2))
