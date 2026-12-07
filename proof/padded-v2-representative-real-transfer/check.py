"""Replay representative real calibration on original V2 vote laws."""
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
SOURCE = HERE / "transfer.rs"
RELEASE = PROOF / "padded-v2-serial-release-bound"
RUNTIME = tuple(RELEASE / name for name in (
    "representative_bounds.py", "test_representative_bounds.py",
    "representative_real_votes.py", "test_representative_real_votes.py",
))
MIDDLE = PROOF / "padded-v2-middle-vote-intervals"
PARENT = MIDDLE / "evidence.json"
PARENT_SHA256 = "9525fce1b6022dcef9cfa16772ceeb588874908e391036014773dc46c8899acb"
MODULES = {
    "transfer": SOURCE,
    "bridge": PROOF / "padded-v2-response-continuation/bridge.rs",
    "intervals": MIDDLE / "intervals.rs",
    "completed": MIDDLE / "completed.rs",
    "middle_application": MIDDLE / "application.rs",
}
CONTROLS = (
    ("reverse_simulator_shift", "signed_transfer",
     "minus(plus(x.reference_gap,real_change(x)),x.simulator_change)",
     "plus(plus(x.reference_gap,real_change(x)),x.simulator_change)"),
    ("claim_uncertified_common_support", "common_counts",
     "if r.equal_certified {0} else {1}", "0"),
    ("drop_target_rate_clip", "signed_transfer",
     "probability(plus(reference_simulator(x),x.simulator_change))",
     "plus(reference_simulator(x),x.simulator_change)"),
    ("replace_original_reference_simulator_weights", "aligned_auxiliary",
     "weight:t.weight,\n        real:if shift", "weight:1,\n        real:if shift"),
)


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("host_law_intervals", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    if sha(PARENT) != PARENT_SHA256:
        raise ValueError("changed strict middle-vote receipt")
    parent = json.loads(PARENT.read_bytes())
    if parent["toolchain"] != identity or parent["strict_flags"] != ["--no-cheating", "--compile"]:
        raise ValueError("unexpected middle-vote toolchain")
    pins = {str(path.relative_to(ROOT)): sha(path)
            for path in (HERE / "check.py", SOURCE, RANK, REJECT, rank["BOUNDARY_CHECK"], PARENT, *RUNTIME)}
    for source in MODULES.values():
        if source!=SOURCE:
            key=str(source.relative_to(ROOT))
            pins[key]=parent["inputs_sha256"][key]

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")

    authenticate()
    for module, source in MODULES.items():
        shutil.copyfile(source, work / (module + ".rs"))
    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {module};\n" for module in MODULES))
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
    rejected = [reject(verifier, [*flags, "--verify-only-module", "transfer", "--verify-function", method, lib],
                       work, work / SOURCE.name, name, method, old, new)
                for name, method, old, new in CONTROLS]
    runtime_tests = 0
    for pattern in ("test_representative_bounds.py", "test_representative_real_votes.py"):
        tests = subprocess.run(
            [sys.executable, "-B", "-m", "unittest", "discover", "-s", str(RELEASE), "-p", pattern],
            cwd=ROOT, text=True, capture_output=True, timeout=60,
        )
        test_count = re.search(r"^Ran (\d+) tests? ", tests.stderr, re.M)
        if tests.returncode or not test_count or int(test_count[1]) == 0:
            raise ValueError(tests.stderr or f"no tests ran for {pattern}")
        runtime_tests += int(test_count[1])
    authenticate()
    return {"verified": count, "rejected": rejected, "strict_flags": strict,
            "runtime_tests": runtime_tests, "article_threads": 1, "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", nargs="?", const="transfer", choices=("transfer",))
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="representative-real-transfer-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
