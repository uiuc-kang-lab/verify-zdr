"""Join the roster comparison to the original addressed poll and service receipt observation."""
import hashlib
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
PROOF = HERE.parent
ROOT = PROOF.parent


def load(name):
    spec = importlib.util.spec_from_file_location(name, PROOF / name / "check.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def install(src):
    roster = src / "lib.rs"
    queue = PROOF / "padded-private-return"
    receipt = PROOF / "padded-joint-receipts"
    # Keep the original queue and cryptographic experiment as separate modules.
    prior = roster.read_text()
    load(queue.name).add_game(roster)
    suffix = roster.read_text()[len(prior):]
    if suffix.count("pub mod experiment;") != 1:
        raise ValueError("queue module")
    roster.write_text(prior + suffix.replace("pub mod experiment;", "pub mod queue_game;"))
    articles = [receipt / "joint_view.rs", receipt / "service.rs"]
    for path in articles:
        shutil.copyfile(path, src / path.name)
    for name in ["addressed.rs", "joint_view.rs", "service.rs"]:
        path = src / name
        data = path.read_text()
        if data.count("experiment as e") != 1:
            raise ValueError(name)
        path.write_text(data.replace("experiment as e", "queue_game as e"))
    observation = PROOF / "padded-receipt-read/observation.rs"
    (src / "returned_receipt.rs").write_text("use vstd::prelude::*;use confined_boundary::effects;\nverus!{\n" +
                                            observation.read_text() + "\n}\n")
    shutil.copyfile(HERE / "delivery.rs", src / "delivery.rs")
    with roster.open("a") as lib:
        for name in ["joint_view", "service", "returned_receipt", "delivery"]:
            lib.write(f"pub mod {name};\n")
    return [*articles, observation, queue / "check.py", PROOF / "ideal-attestation/joint_environment.rs",
            PROOF / "v3-length-experiment/experiment.rs", PROOF / "v3-application-length/application_length.rs",
            PROOF / "v3-receipt-completion/receipt.rs", ROOT / "tee/boundary/src/finite_oracle.rs",
            HERE / "delivery.rs", HERE / "check.py"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(exports, work, cache):
    manifest = PROOF / "padded-roster-v2/roster-exports.json"
    upstream = PROOF / "padded-worker-population/evidence.json"
    pinned = json.loads(manifest.read_bytes())
    if pinned["parent"] != sha(upstream):
        raise ValueError("roster receipt")
    inputs = [manifest]
    artifacts = {(exports if "confined_boundary" in name else cache) / name: pin
                 for name, pin in pinned["exports"].items()}
    if any(sha(path) != pin for path, pin in artifacts.items()):
        raise ValueError("roster export mismatch")
    tools = json.loads((PROOF / "packet-traffic-privacy/evidence.json").read_bytes())["strict"]["tools_sha256"]
    toolkit = Path(os.environ["ZDR_VERUS"]).resolve().parent
    if any(sha(toolkit / name) != pin for name, pin in tools.items()):
        raise ValueError("verifier mismatch")
    (work / "src").mkdir()
    (work / "src/lib.rs").write_text("pub use roster::{blocks,duplex,noise,read,selected,traffic,two,workers};\n")
    deps = ["-L", f"dependency={cache}", "-L", f"dependency={exports}"]
    for name, stem, directory in [("privacy_base", "base", cache), ("roster", "roster", cache),
                                  ("confined_boundary", "confined_boundary", exports)]:
        deps += ["--extern", f"{name}={directory}/lib{name}.rlib", "--import", f"{name}={directory}/{stem}.vir"]

    for name in ["padded-worker-population", "padded-joint-receipts", "padded-private-return"]:
        receipt = PROOF / name / "evidence.json"
        for path, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if sha(ROOT / path) != pin:
                raise ValueError(path)
        inputs.append(receipt)
    inputs += install(work / "src")
    pins = {str(p.relative_to(ROOT)): sha(p) for p in inputs}
    flags = [os.environ["ZDR_VERUS"], "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent", *deps]
    good = subprocess.run([*flags, "--no-cheating", "--compile", "src/lib.rs"], cwd=work,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=600)
    count = re.search(r"^verification results:: (\d+) verified, 0 errors", good.stdout, re.M)
    if good.returncode or not count:
        raise ValueError(good.stdout[-5000:])
    path = work / "src/delivery.rs"
    text = path.read_text()
    controls = [
        ("release_on_service_confirmation", "delivery", "addressed::poll(s.0,a,done)", "addressed::poll(s.0,a,o.confirmed)"),
        ("grant_repeat_poll_after_failed_writer", "preserved", "addressed::poll(s.0,a,s.1[k])", "addressed::poll(s.0,a,true)"),
        ("omit_context_and_attempt", "refused", "!bound(addrs,views,a) || s.1.contains_key(k)",
         "a.socket>=views.len() || s.1.contains_key(k)"),
    ]
    for label, target, old, new in controls:
        if text.count(old) != 1:
            raise ValueError(label)
        path.write_text(text.replace(old, new))
        failed = subprocess.run([*flags, "--verify-only-module", "delivery", "--verify-function", target, "src/lib.rs"],
                                cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=180)
        path.write_text(text)
        if failed.returncode != 1 or not re.search("^error: (postcondition not satisfied|assertion failed)", failed.stdout, re.M):
            raise ValueError(label + failed.stdout[-4000:])
    if any(sha(ROOT / p) != h for p, h in pins.items()):
        raise ValueError("changed input")
    if any(sha(path) != pin for path, pin in artifacts.items()):
        raise ValueError("changed exports")
    return {"verified": {"imported_roster": json.loads(upstream.read_bytes())["verified"], "delivery_graph": int(count[1])}, "rejected_changes": [c[0] for c in controls],
            "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(tmp), Path(sys.argv[2]).resolve()), indent=2, sort_keys=True))
