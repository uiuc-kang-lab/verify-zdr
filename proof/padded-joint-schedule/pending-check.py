"""Check a pending ARM64 request read through intervening V2 actions."""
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
schedule = runpy.run_path(str(HERE / "check.py"))
digest = schedule["digest"]
ROOT = HERE.parents[1]


def check(boundary, roster, work):
    deps, inputs, artifacts = schedule["stage"](boundary, roster, work)
    for name in ("evidence.json", "fragment-evidence.json"):
        receipt = HERE / name
        for path, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if digest(ROOT / path) != pin:
                raise ValueError(path)
        inputs.append(receipt)
    for module in ("fragments", "pending_request"):
        path = HERE / (module + ".rs")
        shutil.copyfile(path, work / "src" / path.name)
        inputs.append(path)
        with (work / "src/lib.rs").open("a") as crate:
            crate.write(f"pub mod {module};\n")
    inputs.append(Path(__file__).resolve())
    pins = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    def verify(options):
        return subprocess.run([os.environ["ZDR_VERUS"], "--crate-type", "lib", "--num-threads", "1",
                               "--rlimit", "40", "--triggers-mode", "silent", *deps, *options, "src/lib.rs"],
                              cwd=work, capture_output=True, text=True, timeout=360)
    good = verify(["--no-cheating", "--compile"])
    count = re.search(r"^verification results:: (\d+) verified, 0 errors$", good.stdout, re.M)
    if good.returncode or not count:
        raise ValueError(good.stdout + good.stderr)
    path = work / "src/pending_request.rs"
    source = path.read_text()
    controls = [
        ("grant_requested_capacity_at_return", "returned", "address:t.address,budget:n})),", "address:t.address,budget:t.capacity})),"),
        ("allow_concurrent_read_at_same_cursor", "other_action", "q.address!=t.address", "true"),
        ("expose_eof_as_data", "source", "crate::fragments::Result::Eof=>Status::Eof", "crate::fragments::Result::Eof=>Status::Positive(1)"),
    ]
    for name, function, old, new in controls:
        if source.count(old) != 1:
            raise ValueError(name)
        path.write_text(source.replace(old, new))
        failed = verify(["--verify-only-module", "pending_request", "--verify-function", function])
        report = failed.stdout + failed.stderr
        if (failed.returncode != 1 or not re.search(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied)", report, re.M)
                or re.search(r"error\[E|resource limit|timed out|internal error", report, re.I)):
            raise ValueError(name + "\n" + report)
    if any(digest(ROOT / p) != h for p,h in pins.items()) or any(digest(p) != h for p,h in artifacts.items()):
        raise ValueError("inputs changed during verification")
    return {"verified": int(count[1]), "inputs_sha256": pins, "rejected_changes": [c[0] for c in controls]}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(temp)), indent=2, sort_keys=True))
