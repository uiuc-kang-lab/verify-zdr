"""Check finite tape reindexing using the service's qualified call-history type."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(work):
    tool = Path(os.environ["ZDR_VERUS"]).resolve()
    receipt = PROOF / "padded-service-draws/evidence.json"
    qualification = PROOF / "padded-packet-submission/evidence.json"
    pinned = json.loads(qualification.read_bytes())
    for root, entries in [(ROOT, json.loads(receipt.read_bytes())["inputs_sha256"]),
                          (tool.parent, pinned["tools_sha256"])]:
        for name, expected in entries.items():
            if sha(root / name) != expected:
                raise ValueError(name)
    modules = [PROOF / "padded-service-draws/order.rs", HERE / "tapes.rs", HERE / "count.rs", HERE / "law.rs"]
    files = [*modules, receipt, qualification, HERE / "check.py"]
    pins = {str(path.relative_to(ROOT)): sha(path) for path in files}
    for module in modules:
        shutil.copyfile(module, work / module.name)
    (work / "lib.rs").write_text("".join(f"pub mod {p.stem};\n" for p in modules))
    flags = [tool, "--crate-type", "lib", "--no-cheating", "--rlimit", "40",
             "--num-threads", "1", "--triggers-mode", "silent"]

    def verify(args):
        return subprocess.run([*flags, *args, "lib.rs"], cwd=work, capture_output=True, text=True, timeout=240)

    positive = verify(["--compile"])
    ok = re.search(r"verification results:: (\d+) verified, 0 errors", positive.stdout)
    if positive.returncode or not ok:
        raise ValueError(positive.stdout + positive.stderr)
    changes = {
        "record_static_ticket_as_ephemeral": ("tapes.rs", "=>Start::Both(k,(p.ephemeral)(h,k,t[1]))", "=>Start::Both(k,(p.ephemeral)(h,k,t[0]))"),
        "steal_next_worker_ticket": ("tapes.rs", "pack(p,h.push(s),t.skip(2),(n-1) as nat)", "pack(p,h.push(s),t.skip(1),(n-1) as nat)"),
        "advance_stream_on_a_skipped_call": ("tapes.rs", "if fixed {2int}else{used(s)}", "if fixed {2int}else{2int}"),
        "invert_reindexed_vote": ("count.rs", "ensures accepts(w,n,|t:Tape| test(f(t)))==accepts(w,n,test)",
                                  "ensures accepts(w,n,|t:Tape| !test(f(t)))==accepts(w,n,test)"),
    }
    # Reusing the static word changes the source's second call but can preserve
    # abstract reindexing. The site-level test protects the two actual ticket positions.
    for name, (file, before, after) in changes.items():
        target = work / file
        source = target.read_text()
        if source.count(before) != 1:
            raise ValueError(name)
        target.write_text(source.replace(before, after))
        failed = verify([])
        target.write_text(source)
        if failed.returncode != 1 or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", failed.stderr, re.M):
            raise ValueError(name + failed.stdout + failed.stderr)
    if any(sha(ROOT / path) != pin for path, pin in pins.items()):
        raise ValueError("source changed")
    return {"verified": int(ok[1]), "rejected_changes": list(changes), "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
