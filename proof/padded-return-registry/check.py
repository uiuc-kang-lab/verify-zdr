"""Verify socket-indexed custody of protected return capabilities."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "padded-private-return"
ROOT = HERE.parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(exports, work):
    spec = importlib.util.spec_from_file_location("returns", PARENT / "check.py")
    parent = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    lib, pins = parent.check(exports, work)
    article = HERE / "registry.rs"
    target = lib.with_name("registry.rs")
    original = article.read_text()
    target.write_text(original)
    with lib.open("a") as f:
        f.write("\npub mod registry;\n")
    flags = [os.environ["ZDR_VERUS"], "--no-cheating", "--num-threads", "1",
             "--crate-type", "rlib", "--rlimit", "50", "--triggers-mode", "silent",
             "--import", f"confined_boundary={exports}/confined_boundary.vir",
             "--extern", f"confined_boundary={exports}/libconfined_boundary.rlib"]

    def run():
        return subprocess.run(flags + ["--compile", lib], cwd=work, text=True, timeout=360,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    good = run()
    count = re.search(r"^verification results:: (\d+) verified, 0 errors", good.stdout, re.M)
    if good.returncode or not count:
        raise ValueError(good.stdout[-4000:])
    mutations = {"ignore_attempt_on_receipt": "row.owner.attempt!=a.attempt || row.held.is_none()",
                 "reuse_a_spent_slot": "row.owner.attempt!=a.attempt || row.used"}
    for name, before in mutations.items():
        if original.count(before) != 1:
            raise ValueError(name)
        after = "row.held.is_none()" if name=="ignore_attempt_on_receipt" else "row.owner.attempt!=a.attempt"
        target.write_text(original.replace(before, after))
        bad = run()
        if bad.returncode != 1 or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", bad.stdout, re.M):
            raise ValueError(name + bad.stdout[-1800:])
    return {"verified": int(count[1]), "rejected_changes": list(mutations),
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in [*pins, article, HERE/"check.py"]}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(work)), indent=2, sort_keys=True))
