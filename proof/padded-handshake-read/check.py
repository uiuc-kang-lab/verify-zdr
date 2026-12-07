"""Verify the source 48-byte flight decoder against the public adaptive cutoff."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PROOF=HERE.parent


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check(exports,work):
    receipt=PROOF/"padded-adaptive-read/evidence.json"
    base=PROOF/"padded-packet-submission/evidence.json"
    original=json.loads(base.read_bytes())
    tool=Path(os.environ["ZDR_VERUS"]).resolve()
    for folder,items in [(ROOT,json.loads(receipt.read_bytes())["inputs_sha256"]),(exports,original["confined_boundary_exports"]),
                         (tool.parent,original["tools_sha256"])]:
        for name,digest in items.items():
            if sha(folder/name)!=digest:raise ValueError(name)
    if sha(Path(subprocess.check_output(["rustup","which","rustc"],text=True).strip()))!=original["rustc_sha256"]:raise ValueError("rustc")
    paths=[HERE/"check.py",HERE/"flight.rs",HERE/"native.rs",PROOF/"padded-adaptive-read/read.rs",receipt,base,ROOT/"tee/boundary/src/effects.rs"]
    pins={str(p.relative_to(ROOT)):sha(p) for p in paths}
    src=work/"src";src.mkdir()
    for p in [HERE/"flight.rs",HERE/"native.rs",PROOF/"padded-adaptive-read/read.rs"]:shutil.copyfile(p,src/p.name)
    lib=src/"lib.rs";lib.write_text("pub mod flight;pub mod read;\n")
    flags=[tool,"--num-threads","1","--triggers-mode","silent","--edition","2021",
           "--import",f"confined_boundary={exports}/confined_boundary.vir","--extern",f"confined_boundary={exports}/libconfined_boundary.rlib"]
    def run(args):
        return subprocess.run([*flags,*args],cwd=work,text=True,capture_output=True,timeout=160)
    args=["--crate-type","rlib",lib]
    good=run(["--no-cheating","--compile",*args]);count=re.search(r"verification results:: (\d+) verified, 0 errors",good.stdout)
    if good.returncode or not count:raise ValueError(good.stdout+good.stderr)
    native=run(["--no-cheating","--compile","-o",work/"replay",src/"native.rs"])
    if native.returncode:raise ValueError(native.stdout+native.stderr)
    output=subprocess.check_output([work/"replay"],text=True).strip()
    if output!="33708 source frame reads":raise ValueError(output)
    source=(src/"flight.rs").read_text()
    changes=[("promote_short_flight","correspondence","result==(if k==52","result==(if k>=51"),
             ("skip_first_payload_byte","correspondence","else{k-4};","else{k-5};"),
             ("reduce_decoder_limit","receive","read_frame(io,buf,48)","read_frame(io,buf,47)")]
    for label,fn,a,b in changes:
        (src/"flight.rs").write_text(source.replace(a,b,1))
        bad=run(["--verify-only-module","flight","--verify-function",fn,*args])
        if bad.returncode!=1 or not re.search("error: (postcondition not satisfied|assertion failed|precondition not satisfied)",bad.stderr):
            raise ValueError(label+bad.stdout+bad.stderr)
    if any(sha(ROOT/n)!=h for n,h in pins.items()):raise ValueError("changed inputs")
    return dict(verified=int(count[1]),native_cases=33708,rejected_changes=[c[0] for c in changes],inputs_sha256=pins)


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(tmp)),sort_keys=True,indent=2))
