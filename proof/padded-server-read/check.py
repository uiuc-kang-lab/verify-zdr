"""Strictly verify fixed-width reads through handler invocation, emission and receipt confirmation."""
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
    handler=HERE.parent/'padded-handler'
    send=HERE.parent/'padded-confirmed-response'
    reader=HERE.parent/'padded-fixed-read'
    for parent in [handler,send,reader]:
        for name,v in json.loads((parent/'evidence.json').read_bytes())['inputs_sha256'].items():
            if sha(ROOT/name)!=v: raise ValueError(name)
    article=HERE/'service.rs'
    lib=staged.stage(work,client_extension=approval,extra_modules=[issued,send/'confirmed.rs'])
    lib.write_text(lib.read_text()+'pub mod fixed_read;\n')
    lib.with_name('fixed_read.rs').write_bytes((reader/'reader.rs').read_bytes())
    local=lib.with_name('issued.rs')
    prefix=issued.read_text()+'\n'+(handler/'handler.rs').read_text()+'\n'
    source=article.read_text()
    local.write_text(prefix+source)
    flags=[tool,"--import",f"confined_boundary={exports}/confined_boundary.vir",
           "--extern",f"confined_boundary={exports}/libconfined_boundary.rlib","--crate-type","rlib",
           "--crate-name","padded_server_read","--num-threads","1","--triggers-mode","silent","--out-dir",work]
    def verify(opts):
        return subprocess.run([*flags,*opts,lib],cwd=work,capture_output=True,text=True,timeout=240)
    good=verify(["--no-cheating","--compile"])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise ValueError(good.stdout+good.stderr)
    changes=[("skip_ingress","serve","if !fixed_read::read(io,input)","if false"),
             ("retain_response_plaintext","serve","handler_composition::clear(response);\n        proof", "proof"),
             ("skip_confirmation","serve","let status=confirmed::respond::<P,I,D>(pending,io,&response[..n],tx,wire);",
              "let status=confirmed::Result::Confirmed;")]
    for label,fn,a,b in changes:
        if source.count(a)!=1: raise ValueError(label)
        local.write_text(prefix+source.replace(a,b))
        bad=verify(["--verify-only-module","issued","--verify-function",fn])
        if bad.returncode!=1 or not re.search('error: (assertion failed|postcondition not satisfied)',bad.stderr):
            raise ValueError(label+'\n'+bad.stdout+bad.stderr)
    files=[*(p/"evidence.json" for p in [reader,send,handler]),HERE/"check.py",article,SHARED,issued,issuing,receipt,approval,approved,ops,profile,lower,ROOT/"tee/boundary/src/server.rs",ROOT/"tee/boundary/src/client.rs"]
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
