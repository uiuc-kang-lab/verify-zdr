"""Check the executable public dummy generator against the reached roster row."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(exports, work, cache):
    manifest = PROOF / "padded-roster-v2/roster-exports.json"
    upstream = PROOF / "padded-worker-population/evidence.json"
    pinned = json.loads(manifest.read_bytes())
    if pinned["parent"] != sha(upstream):
        raise ValueError("roster receipt")
    inputs = [manifest, PROOF / "packet-traffic-privacy/evidence.json"]
    artifacts = {(exports if "confined_boundary" in name else cache) / name: pin
                 for name, pin in pinned["exports"].items()}
    if any(sha(path) != pin for path, pin in artifacts.items()):
        raise ValueError("roster export mismatch")
    tools = json.loads((PROOF / "packet-traffic-privacy/evidence.json").read_bytes())["strict"]["tools_sha256"]
    toolkit = Path(os.environ["ZDR_VERUS"]).resolve().parent
    if any(sha(toolkit / name) != pin for name, pin in tools.items()):
        raise ValueError("verifier mismatch")
    (work / "src").mkdir()
    (work / "src/lib.rs").write_text("pub mod operations;pub mod receipt;pub mod generator;pub mod slots;")
    (work / "padded-record").mkdir()
    for source,dest in [(PROOF / "padded-record/codec.rs","padded-record/codec.rs"),
                        (PROOF / "padded-channel-operations/operations.rs","src/operations.rs"),
                        (PROOF / "padded-delivery-receipt/receipt.rs","src/receipt.rs"),
                        (HERE / "generator.rs","src/generator.rs"),(HERE / "slots.rs","src/slots.rs")]:
        shutil.copyfile(source,work / dest)
        inputs.append(source)
    deps = ["-L", f"dependency={cache}", "-L", f"dependency={exports}"]
    for name, stem, directory in [("privacy_base", "base", cache), ("roster", "roster", cache),
                                  ("confined_boundary", "confined_boundary", exports)]:
        deps += ["--extern", f"{name}={directory}/lib{name}.rlib", "--import", f"{name}={directory}/{stem}.vir"]

    for name in ["padded-worker-population", "padded-delivery-receipt", "padded-stock-operands"]:
        receipt = PROOF / name / "evidence.json"
        for path, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if sha(ROOT / path) != pin:
                raise ValueError(path)
        inputs.append(receipt)
    inputs.append(HERE / "check.py")
    pins = {str(p.relative_to(ROOT)): sha(p) for p in inputs}
    flags = [os.environ["ZDR_VERUS"], "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent", *deps]
    good = subprocess.run([*flags, "--no-cheating", "--compile", "src/lib.rs"], cwd=work,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=600)
    count = re.search(r"^verification results:: (\d+) verified, 0 errors", good.stdout, re.M)
    if good.returncode or not count:
        raise ValueError(good.stdout[-5000:])
    controls = [
        ("request_uses_responder_operand","generator","request","seal(&mut client,Direction::Initiator,request_cap)","seal(&mut client,Direction::Responder,request_cap)"),
        ("omit_dummy_request_check","generator","respond","if opened[i]!=expected[i]","if false"),
        ("reverse_server_split","slots","provenance","second_mix::server_keys(server,ck2)","second_mix::client_keys(server,ck2)"),
        ("receipt_wrong_role","slots","alternate","ack==confined_boundary::effects::frame(D::digest(r.skip(4))@)","ack==confined_boundary::effects::frame(D::digest(q.skip(4))@)"),
    ]
    for label, module, target, old, new in controls:
        path=work / "src" / (module+".rs")
        text=path.read_text()
        if text.count(old) != 1:
            raise ValueError(label)
        path.write_text(text.replace(old, new))
        failed = subprocess.run([*flags, "--verify-only-module", module, "--verify-function", target, "src/lib.rs"],
                                cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=180)
        path.write_text(text)
        if failed.returncode != 1 or not re.search("^error: (postcondition not satisfied|assertion failed|precondition not satisfied|invariant not satisfied)", failed.stdout, re.M):
            raise ValueError(label + failed.stdout[-4000:])
    if any(sha(ROOT / p) != h for p, h in pins.items()):
        raise ValueError("changed input")
    if any(sha(path) != pin for path, pin in artifacts.items()):
        raise ValueError("changed exports")
    return {"verified": {"imported_roster": json.loads(upstream.read_bytes())["verified"], "generator_graph": int(count[1])}, "rejected_changes": [c[0] for c in controls],
            "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(tmp), Path(sys.argv[2]).resolve()), indent=2, sort_keys=True))
