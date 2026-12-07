"""Join addressed byte routing to the actual return queue and receipt checker."""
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


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def install(src):
    """Extend a crate which already staged the qualified roster-delivery modules."""
    lib = src / "lib.rs"
    online = PROOF / "padded-worker-population/online.rs"
    shutil.copyfile(online, src / "online.rs")
    shutil.copyfile(HERE / "schedule.rs", src / "schedule.rs")
    shutil.copyfile(HERE / "public_frames.rs", src / "public_frames.rs")
    with lib.open("a") as file:
        file.write("pub use roster::{probability,routing,stopped};\npub mod online;\npub mod schedule;pub mod public_frames;\n")
    return [online, HERE / "schedule.rs", HERE / "public_frames.rs", HERE / "check.py"]


def stage(boundary, roster, work):
    parent = PROOF / "padded-roster-delivery"
    spec = importlib.util.spec_from_file_location("parent_delivery", parent / "check.py")
    prior = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(prior)
    manifest = PROOF / "padded-roster-v2/roster-exports.json"
    exports = json.loads(manifest.read_bytes())
    if exports["parent"] != digest(PROOF / "padded-worker-population/evidence.json"):
        raise ValueError("different roster")
    files = {((boundary if "confined_boundary" in n else roster) / n): h for n,h in exports["exports"].items()}
    if any(digest(f) != h for f,h in files.items()):
        raise ValueError("different closure")
    inputs = [manifest, PROOF / "packet-traffic-privacy/evidence.json"]
    toolkit = Path(os.environ["ZDR_VERUS"]).resolve().parent
    for name, pin in json.loads(inputs[1].read_bytes())["strict"]["tools_sha256"].items():
        if digest(toolkit / name) != pin:
            raise ValueError(name)
    for receipt in [parent / "evidence.json", PROOF / "padded-worker-population/online-evidence.json"]:
        for name,pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if digest(ROOT / name) != pin:
                raise ValueError(name)
        inputs.append(receipt)
    src = work / "src"
    src.mkdir()
    (src / "lib.rs").write_text("pub use roster::{blocks,duplex,noise,read,selected,traffic,two,workers};\n")
    inputs += prior.install(src) + install(src)
    deps = ["-L", f"dependency={roster}", "-L", f"dependency={boundary}"]
    for crate, stem, directory in [("privacy_base", "base", roster), ("roster", "roster", roster),
                                   ("confined_boundary", "confined_boundary", boundary)]:
        deps += ["--extern", f"{crate}={directory}/lib{crate}.rlib", "--import", f"{crate}={directory}/{stem}.vir"]
    return deps, inputs, files


def check(boundary, roster, work):
    deps,inputs,files=stage(boundary,roster,work)
    pins={str(p.relative_to(ROOT)):digest(p) for p in inputs}
    flags=[os.environ["ZDR_VERUS"],"--crate-type","lib","--num-threads","1","--rlimit","40","--triggers-mode","silent",*deps]
    def run(options):
        return subprocess.run([*flags,*options,"src/lib.rs"],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                              text=True,timeout=600)
    good=run(["--no-cheating","--compile"])
    count=re.search(r"^verification results:: (\d+) verified, 0 errors",good.stdout,re.M)
    if good.returncode or not count:raise ValueError(good.stdout[-6000:])
    path=work/"src/schedule.rs";original=path.read_text()
    controls=[
        ("skip_response_completion","schedule","access","if !eligible(s,idx,a) {log(s,signal","if false {log(s,signal"),
        ("reuse_consumed_confirmation","schedule","confirmation","pending:s.pending.remove(k)","pending:s.pending"),
        ("peek_at_unlaunched_worker","schedule","extension","let view=v.take(s.c.len() as int);let a=r::answer","let view=v;let a=r::answer"),
        ("drop_earlier_response_fragment","public_frames","read","Some(j::bytes(resp)+b)","Some(b)"),
    ]
    for label,module,target,old,new in controls:
        if original.count(old)!=1:raise ValueError(label)
        path.write_text(original.replace(old,new))
        result=run(["--verify-only-module",module,"--verify-function",target])
        path.write_text(original)
        if result.returncode!=1 or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)",result.stdout,re.M):
            raise ValueError(label+result.stdout[-5000:])
    if any(digest(ROOT/p)!=h for p,h in pins.items()) or any(digest(p)!=h for p,h in files.items()):
        raise ValueError("input changed")
    return {"verified":int(count[1]),"rejected_changes":[row[0] for row in controls],"inputs_sha256":pins}


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(temp)),sort_keys=True,indent=2))
