"""Check the fixed-width protected return against the original addressed ideal poll."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import hashlib
import importlib.util

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check(exports,work):
    specs=["v3-receipt-completion","v3-length-experiment","padded-approved-session","padded-handler","padded-stock-operands"]
    pins=[HERE/"check.py",HERE/"private_return.rs",PROOF/"v3-application-length/application_length.rs"]
    for name in specs:
        path=PROOF/name/"evidence.json"
        for f,h in json.loads(path.read_bytes())['inputs_sha256'].items():
            if sha(ROOT/f)!=h:raise ValueError(f)
        pins.append(path)
    parent=PROOF/"padded-packet-submission/evidence.json"
    cert=json.loads(parent.read_bytes())
    verifier=Path(os.environ['ZDR_VERUS']).resolve()
    for directory,values in [(exports,cert['confined_boundary_exports']),(verifier.parent,cert['tools_sha256'])]:
        for f,h in values.items():
            if sha(directory/f)!=h:raise ValueError(f)
    if sha(Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip()))!=cert['rustc_sha256']:raise ValueError("rustc")
    spec=importlib.util.spec_from_file_location('endpoint_stage',PROOF/'padded-approved-session/stage.py')
    endpoint=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(endpoint)
    lib=endpoint.stage(work,client_extension=PROOF/'padded-approved-session/approved.rs',
                       extra_modules=[PROOF/'padded-issued-session/issued.rs',HERE/'private_return.rs'])
    with lib.with_name('issued.rs').open('a') as f:f.write((PROOF/'padded-handler/handler.rs').read_text())
    add_game(lib)
    return lib,[*pins,parent]


def add_game(lib):
    addr=(PROOF/'v3-application-length/application_length.rs').read_text().split('verus! {\n')[1].split('#[derive',2)
    if len(addr)!=3:raise ValueError('different application address section')
    poll=(PROOF/'v3-receipt-completion/receipt.rs').read_text().split('verus! {\n')[1].split("impl<'p,")[0]
    lib.with_name('addressed.rs').write_text('use vstd::prelude::*;use crate::{joint,experiment as e};\nverus! {\n#[derive'+addr[1]+poll+'}\n')
    with lib.open('a') as f:
        f.write(f'#[path="{PROOF}/ideal-attestation/joint_environment.rs"] pub mod joint;\n'
                f'#[path="{PROOF}/v3-length-experiment/experiment.rs"] pub mod experiment;\npub mod addressed;\n')
    return lib


def verify(exports,work):
    lib,pins=check(exports,work)
    verifier=Path(os.environ['ZDR_VERUS']).resolve()
    flags=[verifier,'--import',f'confined_boundary={exports}/confined_boundary.vir','--extern',
        f'confined_boundary={exports}/libconfined_boundary.rlib','--crate-type','rlib','--num-threads','1','--triggers-mode','silent']
    def run(opts):
        return subprocess.run([*flags,*opts,lib],cwd=work,capture_output=True,text=True,timeout=240)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'verification results:: (\d+) verified, 0 errors',good.stdout)
    if good.returncode or not count:raise ValueError(good.stdout+good.stderr)
    article=lib.with_name('private_return.rs')
    text=article.read_text()
    changes=[('release_stock_bytes','complete','Some(held.record)','{let mut replacement=Vec::new();replacement.extend_from_slice(&stock);Some(replacement)}'),
             ('accept_partial_receipt','complete','!=Some((0,10)) {return None;}','!=Some((0,10)) {return Some(held.record);}'),
             ('publish_handler_bytes_on_wire','publish','send_response(pending,&stock,','send_response(pending,&response[..n],'),
             ('leak_true_length_to_simulator','publication','..s.0},s.1)','..s.0},s.1.insert(k,m.len()))')]
    for name,method,a,b in changes:
        if text.count(a)!=1:raise ValueError(name)
        article.write_text(text.replace(a,b))
        bad=run(['--verify-only-module','private_return','--verify-function',method])
        if bad.returncode!=1 or not re.search('error: (postcondition not satisfied|assertion failed)',bad.stderr):
            raise ValueError(name+bad.stdout+bad.stderr)
    return dict(verified=int(count[1]),rejected_changes=[r[0] for r in changes],
                inputs_sha256={str(p.relative_to(ROOT)):sha(p) for p in pins})

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(sys.argv[1]).resolve(),Path(tmp)),indent=2,sort_keys=True))
