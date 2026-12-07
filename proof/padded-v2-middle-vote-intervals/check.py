"""Replay sharp directed bounds for the original stopped vote rosters."""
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
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "intervals.rs"
COMPLETED = HERE / "completed.rs"
APPLICATION = HERE / "application.rs"
RELEASE = PROOF / "padded-v2-serial-release-bound"
PRICING = (RELEASE / "middle_votes.py", RELEASE / "test_middle_votes.py")
BRIDGE = PROOF / "padded-v2-response-continuation/bridge.rs"
CONTINUATION_PRICING = PROOF / "padded-v2-response-continuation-pricing/price.py"
PARENT = BRIDGE.with_name("evidence.json")
PARENT_SHA256 = "1b81c35b20ef355ec8f605542fa6707357e79ea9c7f5665009acb08f24fd925b"
CONTROLS = (
    ("intervals", "drop_unknown_from_upper_mass", "fill_bounds",
     "if r.known == Some(false) { 0 } else { r.weight }",
     "if r.known == Some(true) { r.weight } else { 0 }"),
    ("intervals", "use_left_roster_as_right_denominator", "tight",
     "upper: high(left)-low(right)", "upper: high(left)-share(mass(right).lower,mass(left).total)"),
    ("intervals", "discard_negative_middle_endpoint", "compose_price",
     "let lower = bounds.lower-release-response;", "let lower = -release-response;"),
    ("completed", "ignore_upper_simulator_probability", "enclose",
     "r.lower-s.upper,middle.lower", "r.lower-s.lower,middle.lower"),
    ("application", "give_unsupported_tape_zero_allowance", "fallbacks",
     "lower:-1real, upper:1real", "lower:0real, upper:0real"),
)


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("host_law_intervals", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    if sha(PARENT) != PARENT_SHA256:
        raise ValueError("changed strict response continuation receipt")
    parent = json.loads(PARENT.read_bytes())
    if parent["toolchain"] != identity or parent["strict_flags"] != ["--no-cheating", "--compile"]:
        raise ValueError("unexpected response continuation toolchain")
    pins = {str(path.relative_to(ROOT)): sha(path)
            for path in (HERE / "check.py", SOURCE, COMPLETED, APPLICATION, *PRICING, RANK, REJECT, rank["BOUNDARY_CHECK"], PARENT)}
    for trusted in (BRIDGE, CONTINUATION_PRICING):
        key = str(trusted.relative_to(ROOT))
        pins[key] = parent["inputs_sha256"][key]

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")

    authenticate()
    for source in (SOURCE, BRIDGE, COMPLETED, APPLICATION):
        shutil.copyfile(source, work / source.name)
    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {source.stem};\n" for source in (SOURCE, BRIDGE, COMPLETED, APPLICATION)))
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    if focus:
        code, output = verifier.run([*flags, "--verify-only-module", focus, lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [reject(verifier, [*flags, "--verify-only-module", module, "--verify-function", method, lib],
                       work, work / (module + ".rs"), name, method, old, new)
                for module, name, method, old, new in CONTROLS]
    tests = subprocess.run(
        [sys.executable, "-B", "-m", "unittest", "discover", "-s", str(RELEASE),
         "-p", PRICING[1].name], cwd=ROOT, text=True, capture_output=True, timeout=60,
    )
    result = re.search(r"^Ran (\d+) tests? ", tests.stderr, re.M)
    if tests.returncode or not result or int(result[1]) == 0:
        raise ValueError(tests.stderr or "no middle vote pricing tests ran")
    authenticate()
    return {"verified": count, "pricing_tests": int(result[1]), "rejected": rejected, "strict_flags": strict,
            "article_threads": 1, "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", nargs="?", const="intervals", choices=("intervals", "completed", "application"))
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="middle-vote-intervals-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
