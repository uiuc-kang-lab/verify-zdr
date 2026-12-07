"""Verify the issued responder invokes the original Handler on an authenticated, unpadded request."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
SHARED=HERE.parent/"padded-approved-session/stage.py"
spec=importlib.util.spec_from_file_location("shared_endpoint",SHARED)
shared=importlib.util.module_from_spec(spec)
spec.loader.exec_module(shared)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def qualify(exports,work):
    issued=HERE.parent/"padded-issued-session"
    original=issued/"issued.rs"
    qualified=issued/"evidence.json"
    lower=HERE.parent/"padded-packet-submission/evidence.json"
    pins=json.loads(lower.read_bytes())
    for name,v in json.loads(qualified.read_bytes())["inputs_sha256"].items():
        if sha(ROOT/name)!=v: raise ValueError(name)
    for name,v in pins["confined_boundary_exports"].items():
        if sha(exports/name)!=v: raise ValueError(name)
    verifier=Path(os.environ["ZDR_VERUS"])
    for name,v in pins["tools_sha256"].items():
        if sha(verifier.parent/name)!=v: raise ValueError(name)
    rustc=Path(subprocess.check_output(["rustup","which","rustc"],text=True).strip())
    if sha(rustc)!=pins["rustc_sha256"]: raise ValueError("rustc")
    lib=shared.stage(work,client_extension=HERE.parent/"padded-approved-session/approved.rs",extra_modules=[original])
    staged=lib.with_name("issued.rs")
    article=HERE/"handler.rs"
    source=article.read_text()
    def run(extension,opts):
        staged.write_text(original.read_text()+"\n"+extension)
        flags=[verifier,"--import",f"confined_boundary={exports}/confined_boundary.vir",
               "--extern",f"confined_boundary={exports}/libconfined_boundary.rlib","--crate-type","rlib",
               "--crate-name","padded_handler","--num-threads","1","--triggers-mode","silent","--out-dir",work]
        return subprocess.run([*flags,*opts,lib],cwd=work,capture_output=True,text=True,timeout=240)
    good=run(source,["--no-cheating","--compile"])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise ValueError(good.stdout+good.stderr)
    changes=[
        ("expose_request_header_to_handler","&request[9..request_len]","&request[..request_len]"),
        ("invoke_before_size_refusal","handler_composition::clear(scratch);","let _=handler.invoke(&[],response);\n            handler_composition::clear(scratch);"),
        ("substitute_handler_completion","&request[..request_len],completion);","&request[..request_len],confined_boundary::Completion::Failed);"),
        ("retain_unreleased_tail","handler_composition::clear(&mut response[n..]);",""),
    ]
    for label,a,b in changes:
        if source.count(a)!=1: raise ValueError(label)
        bad=run(source.replace(a,b),["--verify-only-module","issued","--verify-function","process"])
        if bad.returncode!=1 or not re.search("error: (assertion failed|postcondition not satisfied)",bad.stderr):
            raise ValueError(label+"\n"+bad.stdout+bad.stderr)
    files=[HERE/"check.py",article,qualified,SHARED,original,lower,ROOT/"tee/boundary/src/composition.rs",ROOT/"tee/boundary/src/lib.rs"]
    return {"strict_verified":int(count[1]),"rejected_changes":[x[0] for x in changes],"inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in files}}

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("exports",type=Path)
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(qualify(cli.parse_args().exports.resolve(),Path(tmp)),indent=2,sort_keys=True))
