"""Verify the consuming comparison-side submission against the issued request receiver."""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = HERE.parent / "padded-private-request"
spec = importlib.util.spec_from_file_location("request_proof", PARENT / "check.py")
request_proof = importlib.util.module_from_spec(spec)
spec.loader.exec_module(request_proof)


def install(lib):
    # Forward two existing send facts through the approved client contract.
    # The two ghost clauses leave its executable body exactly as qualified.
    client = lib.with_name("client.rs")
    anchor = "&&& final(wire).len()==self.approval().max_request+33"
    clauses = """&&& crate::submission::formatted(next.transport().sent()[0],m,self.approval().max_request)
                &&& final(wire)@==padded_packet::packet_frame(final(wire)@.skip(4))
                """
    source = client.read_text()
    if source.count(anchor) != 1:
        raise ValueError("changed client send declaration")
    client.write_text(source.replace(anchor, clauses + anchor))
    shutil.copyfile(HERE / "submission.rs", lib.with_name("submission.rs"))
    with lib.open("a") as stream:
        stream.write("pub mod submission;\n")


def verify(exports, work):
    lib, pins = request_proof.stage(exports, work)
    install(lib)
    receipt = PARENT / "evidence.json"
    digest = request_proof.parent.sha
    for name, expected in json.loads(receipt.read_bytes())["inputs_sha256"].items():
        if digest(ROOT / name) != expected:
            raise ValueError(name)
    pins += [receipt, HERE / "check.py", HERE / "submission.rs"]
    hashes = {str(p.relative_to(ROOT)): digest(p) for p in pins}
    flags = [os.environ["ZDR_VERUS"], "--num-threads", "1", "--crate-type", "rlib",
             "--triggers-mode", "silent", "--import", f"confined_boundary={exports}/confined_boundary.vir",
             "--extern", f"confined_boundary={exports}/libconfined_boundary.rlib"]

    def run(extra):
        return subprocess.run([*flags, *extra, lib], cwd=work, capture_output=True, text=True, timeout=300)

    good = run(["--no-cheating", "--compile"])
    count = re.search(r"verification results:: (\d+) verified, 0 errors", good.stdout)
    if good.returncode or not count:
        raise ValueError(good.stdout + good.stderr)
    article = lib.with_name("submission.rs")
    source = article.read_text()
    changes = [
        ("send_original_body", "submit", "padded_send(&zero,&stock,", "padded_send(&zero,body,"),
        ("save_stock_instead_of_original", "submit", "original.extend_from_slice(body)", "original.extend_from_slice(&stock)"),
        ("replace_request_wire", "Submitted::publish", "h,&original,&self.frame,", "h,&original,&[],"),
        ("replace_owner_socket", "Submitted::publish", "publish(self.address,ready", "publish(Address{socket:0,..self.address},ready"),
    ]
    for label, method, old, new in changes:
        if source.count(old) != 1:
            raise ValueError(label)
        article.write_text(source.replace(old, new))
        bad = run(["--verify-only-module", "submission", "--verify-function", method])
        if bad.returncode != 1 or not re.search(r"error: (assertion failed|postcondition not satisfied|precondition not satisfied)", bad.stderr):
            raise ValueError(label + bad.stdout + bad.stderr)
    if any(digest(ROOT / name) != expected for name, expected in hashes.items()):
        raise ValueError("qualification input changed")
    return dict(verified=int(count[1]), rejected_changes=[c[0] for c in changes], inputs_sha256=hashes)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(sys.argv[1]).resolve(), Path(tmp)), indent=2, sort_keys=True))
