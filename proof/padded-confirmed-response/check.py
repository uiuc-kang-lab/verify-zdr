"""Strictly verify issued sending, frame writing and confirmation of the exact retained response."""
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
spec=importlib.util.spec_from_file_location("staged_endpoint",SHARED)
staged=importlib.util.module_from_spec(spec)
spec.loader.exec_module(staged)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check(exports,work):
    lower=ROOT/"proof/padded-packet-submission/evidence.json"
    pins=json.loads(lower.read_bytes())
    ops=ROOT/"proof/padded-channel-operations/evidence.json"
    profile=ROOT/"proof/padded-profile-binding/evidence.json"
    approved=ROOT/"proof/padded-approved-session/evidence.json"
    issued=ROOT/"proof/padded-issued-session/issued.rs"
    issuing=ROOT/"proof/padded-issued-session/evidence.json"
    receipt=ROOT/"proof/padded-delivery-receipt/evidence.json"
    approval=ROOT/"proof/padded-approved-session/approved.rs"
    for prior,field in [(issuing,"inputs_sha256"),(receipt,"inputs_sha256"),(ops,"inputs_sha256"),(profile,"inputs_sha256"),(approved,"inputs_sha256")]:
        for name,v in json.loads(prior.read_bytes())[field].items():
            if sha(ROOT/name)!=v: raise ValueError("changed "+name)
    for name,v in pins['confined_boundary_exports'].items():
        if sha(exports/name)!=v: raise ValueError("changed "+name)
    tool=Path(os.environ['ZDR_VERUS'])
    for name,v in pins['tools_sha256'].items():
        if sha(tool.parent/name)!=v: raise ValueError("changed "+name)
    rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
    if sha(rustc)!=pins['rustc_sha256']: raise ValueError('different rustc')
    article=HERE/'confirmed.rs'
    lib=staged.stage(work,client_extension=approval,extra_modules=[issued,article])
    local=lib.with_name('confirmed.rs')
    source=article.read_text()
    local.write_text(source)
    flags=[tool,"--import",f"confined_boundary={exports}/confined_boundary.vir",
           "--extern",f"confined_boundary={exports}/libconfined_boundary.rlib","--crate-type","rlib",
           "--crate-name","padded_confirmed_response","--num-threads","1","--triggers-mode","silent","--out-dir",work]
    def verify(opts):
        return subprocess.run([*flags,*opts,lib],cwd=work,capture_output=True,text=True,timeout=240)
    good=verify(["--no-cheating","--compile"])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise ValueError(good.stdout+good.stderr)
    changes=[("confirm_other_ciphertext","respond","receipt::confirm::<I,D>(io,frame)","receipt::confirm::<I,D>(io,&frame[..4])"),
             ("read_receipt_after_failed_write","respond","{return Result::WriteFailed;}","{let _=receipt::confirm::<I,D>(io,frame);return Result::WriteFailed;}"),
             ("confirm_without_sending","respond","if effects::write_frame(io,cipher,cipher.len()).is_err()", "if false")]
    for label,fn,a,b in changes:
        if source.count(a)!=1: raise ValueError(label)
        local.write_text(source.replace(a,b))
        bad=verify(["--verify-only-module","confirmed","--verify-function",fn])
        if bad.returncode!=1 or not re.search('error: (assertion failed|postcondition not satisfied)',bad.stderr):
            raise ValueError(label+'\n'+bad.stdout+bad.stderr)
    files=[HERE/"check.py",article,SHARED,issued,issuing,receipt,approval,approved,ops,profile,lower,ROOT/"tee/boundary/src/server.rs",ROOT/"tee/boundary/src/client.rs"]
    return {"strict_verified":int(count[1]),"rejected_changes":[x[0] for x in changes],
            "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in files},
            "staged_server_sha256":sha(lib.with_name("server.rs")),
            "staged_preimage_sha256":sha(lib.with_name("preimage.rs"))}

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("exports",type=Path)
    args=cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(args.exports.resolve(),Path(tmp)),indent=2,sort_keys=True))
