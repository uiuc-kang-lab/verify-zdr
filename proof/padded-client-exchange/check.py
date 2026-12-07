"""Verify the approved client exchange at the stream calls of the staged ARM64 adapter."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import shutil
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
    reader=ROOT/"proof/padded-fixed-read/reader.rs"
    read_receipt=ROOT/"proof/padded-fixed-read/evidence.json"
    approval=ROOT/"proof/padded-approved-session/approved.rs"
    for receipt,field in [(ops,"inputs_sha256"),(profile,"inputs_sha256"),(approved,"inputs_sha256")]:
        for name,v in json.loads(receipt.read_bytes())[field].items():
            if sha(ROOT/name)!=v: raise ValueError("changed "+name)
    for name,v in pins['confined_boundary_exports'].items():
        if sha(exports/name)!=v: raise ValueError("changed "+name)
    tool=Path(os.environ['ZDR_VERUS'])
    for name,v in pins['tools_sha256'].items():
        if sha(tool.parent/name)!=v: raise ValueError("changed "+name)
    rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
    if sha(rustc)!=pins['rustc_sha256']: raise ValueError('different rustc')
    for name,h in json.loads(read_receipt.read_bytes())["inputs_sha256"].items():
        if sha(ROOT/name)!=h: raise ValueError(name)
    read=HERE.parent/'padded-client-read'
    article=HERE/'exchange.rs'
    route=HERE.parent/'padded-arm64/request.in'
    adapter=route.read_text()
    # Check the complete order, operands and public sizes in the native I/O path.
    calls=['let (q,r)=established.limits();','let mut request_wire=vec![0;q+33];',
           'let pending=established.padded_send(&[0;8],body,original.as_mut_slice(),send_scratch.as_mut_slice(),',
           '&mut request_wire).ok_or_else(||effect_failed(effects::Error::Protocol))?;',
           'effects::write_frame(&mut io,&request_wire[4..],q+29).map_err(effect_failed)?;',
           'let mut response_wire=vec![0;r+34];',
           'let result=pending.read_and_deliver::<_,ReceiptHash>(&mut io,&mut response_wire,receive_scratch.as_mut_slice(),',
           'plaintext.as_mut_slice());', 'let confined_boundary::client::ReadResult::Delivered(code,n)=result else {',
           'exact.as_mut_slice().copy_from_slice(&plaintext.as_slice()[..n]);']
    if any(adapter.count(c)!=1 for c in calls) or [adapter.index(c) for c in calls]!=sorted(adapter.index(c) for c in calls):
        raise ValueError('different native client application calls')
    for f,h in json.loads((read/'evidence.json').read_bytes())['inputs_sha256'].items():
        if sha(ROOT/f)!=h: raise ValueError(f)
    lib=staged.stage(work,client_extension=approval)
    shutil.copyfile(reader,lib.with_name('fixed_read.rs'))
    with lib.open('a') as stream: stream.write('pub mod fixed_read;\n')
    local=lib.with_name('client.rs')
    source=local.read_text()+'\n'+(read/'client_read.rs').read_text()+'\n'+article.read_text()
    local.write_text(source)
    flags=[tool,"--import",f"confined_boundary={exports}/confined_boundary.vir",
           "--extern",f"confined_boundary={exports}/libconfined_boundary.rlib","--crate-type","rlib",
           "--crate-name","padded_client_read","--num-threads","1","--triggers-mode","silent","--out-dir",work]
    def verify(opts):
        return subprocess.run([*flags,*opts,lib],cwd=work,capture_output=True,text=True,timeout=240)
    good=verify(["--no-cheating","--compile"])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise ValueError(good.stdout+good.stderr)
    changes=[("omit_request_write","exchange","if padded_effects::write_frame(io,&request_wire[4..],q+29).is_err()","if false"),
             ("misclassify_failed_write","exchange","return Exchange::WriteFailed;","return Exchange::SealRejected;"),
             ("send_another_id","exchange","let id=[0u8;8];","let id=[1u8;8];")]
    for label,fn,a,b in changes:
        if source.count(a)!=1: raise ValueError(label)
        local.write_text(source.replace(a,b))
        bad=verify(["--verify-only-module","client","--verify-function",fn])
        if bad.returncode!=1 or not re.search('error: (assertion failed|postcondition not satisfied)',bad.stderr):
            raise ValueError(label+'\n'+bad.stdout+bad.stderr)
    files=[read/'client_read.rs',read/'evidence.json',route,HERE/"check.py",article,reader,read_receipt,SHARED,approval,approved,ops,profile,lower,ROOT/"tee/boundary/src/server.rs",ROOT/"tee/boundary/src/client.rs"]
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
