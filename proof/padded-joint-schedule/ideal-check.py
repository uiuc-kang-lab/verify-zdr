"""Verify the public simulator and protected receipt functionality split."""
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


def check(boundary, roster, work):
    spec=importlib.util.spec_from_file_location("qualified_schedule", HERE/"check.py")
    parent=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    deps,inputs,files=parent.stage(boundary,roster,work)
    evidence=HERE/"evidence.json"
    for name,pin in json.loads(evidence.read_bytes())["inputs_sha256"].items():
        if digest(ROOT/name)!=pin:raise ValueError(name)
    article=HERE/"ideal.rs"
    shutil.copyfile(article,work/"src/ideal.rs")
    with (work/"src/lib.rs").open("a") as lib:
        lib.write("pub mod ideal;\n")
    inputs += [evidence,article,Path(__file__).resolve()]
    pins={str(p.relative_to(ROOT)):digest(p) for p in inputs}
    flags=[os.environ["ZDR_VERUS"],"--crate-type","lib","--num-threads","1","--rlimit","40","--triggers-mode","silent",*deps]
    def run(options):
        return subprocess.run([*flags,*options,"src/lib.rs"],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                              text=True,timeout=600)
    good=run(["--no-cheating","--compile"])
    count=re.search(r"^verification results:: (\d+) verified, 0 errors",good.stdout,re.M)
    if good.returncode or not count:raise ValueError(good.stdout[-6000:])
    path=work/"src/ideal.rs";original=path.read_text()
    controls=[
        ("suppress_protected_writer","receipt","Some((addr,done))","Some((addr,false))"),
        ("retain_used_confirmation","receipt","pending:m.pending.remove(key)","pending:m.pending"),
        ("forget_public_fragment","public_step","seen:s::record(m.seen,pos,q,a)","seen:m.seen"),
    ]
    for label,target,old,new in controls:
        if original.count(old)!=1:raise ValueError(label)
        path.write_text(original.replace(old,new))
        result=run(["--verify-only-module","ideal","--verify-function",target])
        path.write_text(original)
        if (result.returncode!=1 or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)",result.stdout,re.M)
                or re.search(r"resource limit|error\[E|timed out|internal error",result.stdout,re.I)):
            raise ValueError(label+result.stdout[-5000:])
    if any(digest(ROOT/p)!=h for p,h in pins.items()) or any(digest(p)!=h for p,h in files.items()):
        raise ValueError("input changed")
    return {"verified":int(count[1]),"rejected_changes":[row[0] for row in controls],"inputs_sha256":pins}


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(temp)),sort_keys=True,indent=2))
