"""Replay the original all-action execution-kernel graph."""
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
SOURCE = HERE / "graph.rs"
LOCAL = PROOF / "padded-v2-execution-law-transfer"
RELEASE = PROOF / "padded-v2-serial-release-bound"
CONTROLS = (
    ("discard_the_last_allowed_action", "minimum_bounds",
     "if s <= rest { s } else { rest }", "rest"),
    ("ignore_stop_ballot_disagreement", "selected_lower",
     "minimum((g.actions)(x.left.view), |a: A| child(g,i,x,a), stop_ballot(arm,x))",
     "minimum((g.actions)(x.left.view), |a: A| child(g,i,x,a), 1real)"),
    ("skip_positive_common_successor_closure", "every_reachable_registered",
     "|y: Node<L,R,V>| y.matched && g.nodes.contains((i+1,y))", "|y: Node<L,R,V>| y.matched"),
    ("inflate_original_common_mass", "retained_expect",
     "if x.matched { f(x) } else { 0real }))", "if x.matched { 2real*f(x) } else { 0real }))"),
)


def check(work, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("execution_kernel_graph", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {str(path.relative_to(ROOT)): sha(path)
            for path in (HERE / "check.py", SOURCE, RANK, REJECT, rank["BOUNDARY_CHECK"],
                         RELEASE / "kernel_graph.py", RELEASE / "test_kernel_graph.py")}

    local_receipt = LOCAL / "evidence.json"
    local_data = json.loads(local_receipt.read_bytes())
    if local_data["toolchain"] != identity:
        raise ValueError("inconsistent verifier inputs for execution law transfer")
    pins[str(local_receipt.relative_to(ROOT))] = sha(local_receipt)
    for name, digest in local_data["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting proof input: {name}")

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")

    authenticate()
    target = work / SOURCE.name
    shutil.copyfile(SOURCE, target)
    shutil.copyfile(LOCAL / "transfer.rs", work / "transfer.rs")
    lib = work / "lib.rs"
    lib.write_text("pub mod transfer;\npub mod graph;\n")
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    partial = [*flags, "--verify-only-module", SOURCE.stem]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [reject(verifier, [*partial, "--verify-function", method, lib],
                       work, target, name, method, old, new)
                for name, method, old, new in CONTROLS]
    authenticate()
    return {"verified": count, "rejected": rejected, "strict_flags": strict,
            "article_threads": 1, "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", action="store_true")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="execution-kernel-graph-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
