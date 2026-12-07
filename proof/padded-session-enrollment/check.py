"""Verify the owned socket entry against the qualified session and port bodies."""
import hashlib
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
ROOT = HERE.parents[1]
PARENT = HERE.parent / "padded-session-port"

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def check(boundary, roster, work, focus):
    parent = PARENT / "evidence.json"
    for name, pin in json.loads(parent.read_bytes())["inputs_sha256"].items():
        if digest(ROOT / name) != pin:
            raise ValueError(name)
    deps, inputs, assets = runpy.run_path(str(PARENT / "check.py"))["stage"](boundary, roster, work)
    lane = work / "src/flights/session/lane.rs"
    source = lane.read_text()
    marker = "out.is_none() ==> *final(self)==*old(self) && final(io).observed()==old(io).observed(),"
    if source.count(marker) != 1:
        raise ValueError("unexpected lane receipt contract")
    lane.write_text(source.replace(marker, marker + """
            out.is_some() ==> final(self).response().is_some() && final(self).response().unwrap().source()==old(self).response().unwrap().source()
                && final(self).response().unwrap().buffer()==old(self).response().unwrap().buffer(),
            out==Some(true) ==> final(io).observed()==old(io).observed()+effects::frame(D::digest(old(self).response().unwrap().buffer().wire().skip(4))@),
    """))
    entry = work / "src/enrollment.rs"
    shutil.copyfile(HERE / "enrollment.rs", entry)
    lib = work / "src/lib.rs"
    with lib.open("a") as out:
        out.write("pub mod enrollment;\n")
    inputs += [parent, HERE/"enrollment.rs", Path(__file__).resolve()]
    pins = {str(p.relative_to(ROOT)):digest(p) for p in inputs}
    flags = [os.environ["ZDR_VERUS"], "--crate-type", "lib", "--num-threads", "1", "--rlimit","40","--triggers-mode","silent", *deps]
    def run(opts):
        return subprocess.run([*flags,*opts,lib], cwd=work,text=True,capture_output=True,timeout=650)
    good = run(["--verify-only-module","enrollment"] if focus else ["--no-cheating","--compile"])
    match = re.search(r"verification results:: (\d+) verified, 0 errors",good.stdout)
    if good.returncode or not match:
        raise ValueError((good.stdout+good.stderr)[-9000:])
    if focus:
        return int(match[1])
    before = entry.read_text()
    labels = []
    for label, old, new in [
        ("receipt_from_socket_zero","l.receipt::<I,D>(i,io)","l.receipt::<I,D>(0,io)"),
        ("overwrite_existing_socket","let e=&mut self.entries[k.socket];","let e=&mut self.entries[0];"),
        ("issue_on_wrong_socket","port::issue(service,address,context","port::issue(service,0,context"),
        ("route_to_wrong_owner","self.q,self.r,self.address,rule","self.q,self.r,0,rule"),
        ("consume_on_stale_offset","k.phase==3 && k.offset==0 && matches!","k.phase==3 && matches!"),
    ]:
        if before.count(old)!=1:
            raise ValueError(label)
        entry.write_text(before.replace(old,new))
        bad=run(["--verify-only-module","enrollment"])
        if bad.returncode!=1 or not re.search(r"error: (postcondition not satisfied|precondition not satisfied|assertion failed)",bad.stderr):
            raise ValueError(label+bad.stdout+bad.stderr)
        labels.append(label)
    entry.write_text(before)
    if any(digest(p)!=pin for p,pin in assets.items()):
        raise ValueError("exports changed")
    if any(digest(ROOT / name)!=pin for name,pin in pins.items()):
        raise ValueError("proof inputs changed")
    return {"verified":int(match[1]),"rejected":labels,"inputs_sha256":pins}

if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]),Path(sys.argv[2]),Path(tmp),"--focus" in sys.argv),indent=2,sort_keys=True))
