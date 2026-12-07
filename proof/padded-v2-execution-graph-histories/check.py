"""Verify original histories and finite Stop ballots on every credited graph path."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RANK = HERE.parent / "padded-rank-joint-law/check.py"
REJECT = HERE.parent / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "histories.rs"
RELEASE = HERE.parent / "padded-v2-serial-release-bound"
RUNTIME_PINS = {
    "kernel_graph_histories.py": "b8179fb2edbb2065100d590fefadf8c0cdffc8eeae5cd488ef4cc05020c64c29",
    "test_kernel_graph_histories.py": "dd7c938fabc7012637117a0ac8342e827af348881f4811584a3b88d753eb9ce2",
}


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("execution_graph_histories", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    pins = {
        str(path.relative_to(ROOT)): rank["sha"](path)
        for path in (SOURCE, HERE / "check.py", RANK, REJECT, rank["BOUNDARY_CHECK"])
    }

    pins.update({str((RELEASE / name).relative_to(ROOT)): digest for name, digest in RUNTIME_PINS.items()})
    local = work / SOURCE.name
    shutil.copyfile(SOURCE, local)
    strict = ["--no-cheating", "--compile"]
    flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]
    count = driver.strict([*flags, *strict, local], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    controls = [
        reject(driver, [*flags, "--verify-root", "--verify-function", target, local],
               work, local, label, target, old, new)
        for label, target, old, new in (
            ("discard_the_modeled_public_projection", "edge_projects",
             "            &&& child.trace.public==parent.trace.public.push((action,m.unwrap()))\n", ""),
            ("allow_a_second_incoming_edge_to_change_the_full_history", "edge_reconstructs",
             "            &&& child.trace.modeled==parent.trace.modeled.push((action,modeled))\n", ""),
            ("treat_unknown_ballots_as_agreeing", "unknown_ballot_earns_no_agreement",
             "        _ => false,\n", "        _ => true,\n"),
        )
    ]
    for name, digest in pins.items():
        if rank["sha"](ROOT / name) != digest:
            raise ValueError(f"changed proof source: {name}")
    tests = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-s", str(RELEASE),
                            "-p", "test_kernel_graph_histories.py"], cwd=ROOT, text=True, capture_output=True)
    if tests.returncode:
        raise ValueError(tests.stdout + tests.stderr)
    return {"verified": count, "runtime_tests": "passed", "rejected": controls, "strict_flags": strict,
            "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-v2-execution-graph-histories-") as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
