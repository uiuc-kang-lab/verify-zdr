"""Run the addressed activation gates on two fresh local Noise sessions."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
BASE = PROOF / "padded-simulator-reader"


def check(work):
    previous = runpy.run_path(str(BASE / "native.py"))
    sha = lambda p: previous["digest"](p.read_bytes())
    upstream = BASE / "native-evidence.json"
    formal=HERE/"evidence.json"
    formal_pins=json.loads(formal.read_bytes())["inputs_sha256"]
    if any(sha(ROOT/name)!=value for name,value in formal_pins.items()):
        raise ValueError("qualified activation input changed")
    parent = json.loads(upstream.read_bytes())
    for record in [parent,parent["local_noise"]]:
        if any(sha(ROOT/name)!=value for name,value in record["inputs_sha256"].items()):
            raise ValueError("parent native input changed")
    # Reuse its exact ordinary-Rust package, receipt hash and Snow provider.
    if previous["traffic"](work)!=parent["local_noise"]:
        raise ValueError("baseline traffic fixture")
    tee=work/"tee"
    src=tee/"boundary/src"
    source=(HERE/"activation.rs").read_text()
    marker="pub fn routed("
    if source.count(marker)!=1:
        raise ValueError("roster proof adapter")
    # The native application fixture has no roster game types. The qualified
    # routed wrapper only forwards to Buffer::read, which this test invokes.
    source=source.replace(marker,"#[cfg(verus_keep_ghost)]\n"+marker)
    (src/"activation.rs").write_text(source+"\nuse alloc::vec::Vec;\n")
    with (src/"lib.rs").open("a") as lib:
        lib.write("\npub mod activation;\n")
    shutil.copyfile(HERE/"native.rs",tee/"tests/activation.rs")
    p=subprocess.run(["cargo","test","--offline","--locked","--manifest-path",tee/"Cargo.toml",
                     "-p","confined-tee","--test","activation","--","--nocapture"],cwd=work,
                     env={**os.environ,"CARGO_BUILD_JOBS":"1"},capture_output=True,text=True,timeout=600)
    expected="workers=2 request=16425 response=61474 complete_receipt=36 short_receipt=35 retries=refused"
    if p.returncode or expected not in p.stdout.splitlines() or "1 passed" not in p.stdout:
        raise ValueError(p.stderr[-6500:]+p.stdout)
    files=[HERE/"activation.rs",HERE/"native.rs",HERE/"native.py",formal,upstream,BASE/"native.py"]
    return dict(result=expected,checks=["zero budget and wrong phase keep cursor",
        "cross-worker calls preserve the intended channel","exact request and response fill require positive end probe",
        "oversized reads end with a nonempty final chunk","early calls preserve the pending endpoint",
        "single responder use","full and partial receipt digest checked against returned ciphertext",
        "short receipt consumes pending state even if writer later recovers"],
        inputs_sha256={str(p.relative_to(ROOT)):sha(p) for p in files})


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)),sort_keys=True,indent=2))
