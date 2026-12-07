"""Replay the V2 public simulator, measured service prefix, and partial-I/O controls."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "proof/ideal-attestation"))
import check_prelude as prelude
import check_coupling as coupling


def verify_adapter(verus, work):
    source = HERE / "forward.rs"
    staged = work / source.name
    flags = [verus, "--no-cheating", "--crate-type", "lib", "--triggers-mode", "silent", staged]
    original = source.read_text()
    staged.write_text(original)
    count = prelude.base.strict(flags, work)
    changes = {
        "unaccounted dispatch": ("(next, reply, 1)", "(next, reply, 0)"),
        "dropped observation": ("cut.history.push(reply), calls: cut.calls + cost",
                                "cut.history, calls: cut.calls + cost"),
        "lost continuation": ("protected, history: cut.history.push(reply), calls: cut.calls + cost",
                              "protected: cut.protected, history: cut.history.push(reply), calls: cut.calls + cost"),
    }
    for label, (before, after) in changes.items():
        if original.count(before) != 1:
            raise ValueError(f"ambiguous control: {label}")
        staged.write_text(original.replace(before, after))
        code, output = prelude.base.checked(flags, work)
        if (not code or "postcondition not satisfied" not in output
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
                or re.search(r"error\[E|timed? ?out|resource limit|internal error", output, re.I)):
            raise ValueError(f"missing semantic rejection: {label}\n{output[-1500:]}")
    return count, list(changes)


def main():
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    prior = json.loads(coupling.PREVIOUS.read_bytes())
    for path in (prelude.TEMPLATE, prelude.SOURCE, prelude.VECTORS, Path(prelude.__file__)):
        if prelude.base.sha(path) != prior["source_sha256"][path.name]:
            raise ValueError(f"measured prefix source changed: {path.name}")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        count, controls = verify_adapter(verus, work)
        weighted = prelude.base.strict([verus, "--no-cheating", "--crate-type", "lib",
                                        "--triggers-mode", "silent", HERE / "law.rs"], work)
        # This also checks the exact extracted production prefix and verifies
        # the boundary with the staged protected responder before compiling it.
        boundary, pending = coupling.pending_calls(verus, rustc, work, prior)
        native = prelude.compiled(work / "candidate", rustc, verus)
    print(json.dumps({"v2_forward_verified": count, "negative_controls": controls,
                      "weighted_article_including_dependencies_verified": weighted,
                      "production_prefix_sha256": prior["production_prefix_sha256"],
                      "boundary_verified": boundary, "pending_io": pending, **native}, indent=2))


if __name__ == "__main__":
    main()
