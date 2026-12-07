"""Strict proof of original-occurrence timing credit and exterior coupling."""

import argparse
import json
import os
from pathlib import Path
import re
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
SOURCE = HERE / "coverage.rs"
TRANSPORT = PROOF / "padded-v2-transport-columns"
RESERVES = PROOF / "padded-v2-branch-reserve-optimum"
RELEASE = PROOF / "padded-v2-serial-release-bound"
TEST = "test_branch_timing_occurrences.py"
RUNTIME = tuple(RELEASE / name for name in ("branch_audit.py", "branch_timing_occurrences.py", "timing_audit.py", TEST))
PARENTS = {
    TRANSPORT / "evidence.json": "9b442204a29938b4ef1485aa2e9a0634932827e804e8b762d4a234155b9746f7",
    RESERVES / "evidence.json": "98638c737ac0a5252e8a154538dd876d38a876b371039414c2319d3d292bca81",
}
STRICT = ["--no-cheating", "--compile"]
CONTROLS = (
    ("credit_a_one_sided_timing_certificate", "distinct_occurrence",
     "&& mask.left[a.left as int] && mask.right[a.right as int]",
     "&& (mask.left[a.left as int] || mask.right[a.right as int])"),
    ("discard_unqualified_original_edge_mass", "original_edges",
     "Edge { child:None, ..edge }", "Edge { child:None, arc:transport::Arc { weight:0, ..edge.arc } }"),
    ("omit_the_original_joint_scale", "original_scaled_mass",
     "arcs.map_values(|a:transport::Arc| transport::Arc {weight:mul*a.weight,..a})",
     "arcs.map_values(|a:transport::Arc| transport::Arc {weight:a.weight,..a})"),
)


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("original_occurrence_timing", rank["BOUNDARY_CHECK"])
    sha = rank["sha"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    modules = (
        *(PROOF / "response-token-budget" / f"{stem}.rs" for stem in
          ("adaptive_law", "horizon", "tape_law", "ticket_pairing", "paired_law")),
        PROOF / "padded-common-host-envelope/envelope.rs",
        PROOF / "padded-supported-reply-envelope/supported.rs",
        PROOF / "padded-v2-public-timing-mixture/mixture.rs",
        PROOF / "padded-v2-adaptive-mixture/adaptive_mixture.rs",
        TRANSPORT / "transport.rs", RESERVES / "optimum.rs", SOURCE,
    )
    original_world = PROOF / "padded-v2-silent-stop-law/silent_stop.rs"
    upstream = {str(p.relative_to(ROOT)) for p in (*modules[:-1], original_world)}
    pins = {str(path.relative_to(ROOT)): sha(path)
            for path in (SOURCE, HERE / "check.py", RANK, REJECT, rank["BOUNDARY_CHECK"], *RUNTIME)}
    for path, digest in PARENTS.items():
        if sha(path) != digest:
            raise ValueError(f"changed predecessor receipt: {path.name}")
        parent = json.loads(path.read_bytes())
        if parent["toolchain"] != identity or parent["strict_flags"] != STRICT:
            raise ValueError(f"unqualified predecessor: {path}")
        pins[str(path.relative_to(ROOT))] = digest
        for name, value in parent["inputs_sha256"].items():
            if name in upstream and pins.setdefault(name, value) != value:
                raise ValueError(f"conflicting proof source: {name}")
    if not upstream.issubset(pins):
        raise ValueError(f"unqualified proof source: {sorted(upstream - pins.keys())}")

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")

    authenticate()
    start, end = "pub type Table<", "#[verifier::reject_recursive_types(S)]"
    original = original_world.read_text()
    if original.count(start) != 1 or original.count(end) != 1:
        raise ValueError("changed anchors for the original optional world")
    (work / "silent_stop.rs").write_text(
        "use crate::{adaptive_law as law, envelope as host};\nuse vstd::prelude::*;\nverus! {\n"
        + original[original.index(start):original.index(end)] + "}\n"
    )
    lib = work / "lib.rs"
    lib.write_text("pub mod silent_stop;\n" + "".join(f"pub mod {p.stem};\n" for p in modules))
    for path in modules:
        shutil.copyfile(path, work / path.name)
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    if focus:
        method = [] if focus == "all" else ["--verify-function", focus]
        code, output = driver.run([*flags, "--verify-only-module", SOURCE.stem, *method, lib], work)
        if code:
            raise ValueError(output)
        authenticate()
        return output.strip()
    count = driver.strict([*flags, *STRICT, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    controls = [reject(driver, [*flags, "--verify-only-module", SOURCE.stem, "--verify-function", target, lib],
                       work, work / SOURCE.name, label, target, old, new)
                for label, target, old, new in CONTROLS]
    tests = subprocess.run(
        [sys.executable, "-B", "-m", "unittest", "discover", "-s", str(RELEASE), "-p", TEST],
        cwd=ROOT, capture_output=True, text=True, timeout=60,
    )
    test_count = re.search(r"^Ran (\d+) tests? ", tests.stderr, re.M)
    if tests.returncode or not test_count or int(test_count[1]) == 0:
        raise ValueError(tests.stderr or "no occurrence timing tests ran")
    authenticate()
    return {"verified": count, "rejected": controls, "strict_flags": STRICT,
            "article_threads": 1, "runtime_tests": int(test_count[1]), "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", nargs="?", const="all")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-occurrence-timing-coupling-") as directory:
        result = check(Path(directory), args.focus)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
