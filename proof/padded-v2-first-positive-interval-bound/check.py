"""Replay first-positive interval bounds over the original adaptive deadline."""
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
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
DEADLINE = PROOF / "padded-admitted-dialogue/deadline.rs"
PARENT = DEADLINE.with_name("deadline-evidence.json")
SOURCE = HERE / "interval_first.rs"


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("first_positive_interval_bound", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    strict = ["--no-cheating", "--compile"]
    parent = json.loads(PARENT.read_bytes())
    if parent["strict_flags"] != strict or parent["verified"] <= 0:
        raise ValueError("the original deadline receipt lacks a strict result")
    original = str(DEADLINE.relative_to(ROOT))
    pins = {str(path.relative_to(ROOT)): sha(path)
            for path in (HERE / "check.py", SOURCE, PARENT, RANK, REJECT, rank["BOUNDARY_CHECK"])}
    pins[original] = parent["inputs_sha256"][original]

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed original input: {name}")

    authenticate()
    staged = work / DEADLINE.name
    staged.write_bytes(DEADLINE.read_bytes() + b"\npub mod interval_first;\n")
    (work / "deadline").mkdir()
    target = work / "deadline" / SOURCE.name
    shutil.copyfile(SOURCE, target)
    lib = work / "lib.rs"
    lib.write_text("pub mod deadline;\n")
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    partial = [*flags, "--verify-only-module", "deadline::interval_first"]
    if focus:
        code, output = driver.run([*partial, lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    count = driver.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(driver, [*partial, "--verify-function", "row_orders", lib], work, target,
               "treat_a_possibly_absent_reply_as_guaranteed", "row_orders",
               "(Time::Late, Window::Maybe(_)) => None",
               "(Time::Late, Window::Maybe(lo)) => Some(lo)"),
        reject(driver, [*partial, "--verify-function", "exact_acceptance", lib], work, target,
               "equate_explicit_stop_with_deadline_zero", "exact_acceptance",
               "match d { Some(x) => x+1, None => 0 }",
               "match d { Some(x) => x+1, None => 1 }"),
    ]
    authenticate()
    return {"verified": count, "rejected": rejected, "strict_flags": strict,
            "article_threads": 1, "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", action="store_true")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="first-positive-interval-bound-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
