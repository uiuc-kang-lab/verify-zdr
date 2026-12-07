"""Qualify the padded handler endpoint and specialize its model inside the actual producer crate."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PROOF=HERE.parent
STAGE=PROOF/'padded-approved-session/stage.py'
spec=importlib.util.spec_from_file_location('approved_endpoint_stage',STAGE)
stager=importlib.util.module_from_spec(spec)
spec.loader.exec_module(stager)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check(exports,work):
    handler=PROOF/'padded-handler'
    issued=PROOF/'padded-issued-session/issued.rs'
    approved=PROOF/'padded-approved-session/approved.rs'
    lower=PROOF/'shared-responder-v2/late-private-qualified-exports.json'
    lower_pins=json.loads(lower.read_bytes())
    tools=json.loads((PROOF/'padded-packet-submission/evidence.json').read_bytes())
    for receipt in [handler/'evidence.json',PROOF/'padded-issued-session/evidence.json',PROOF/'padded-approved-session/evidence.json']:
        for f,h in json.loads(receipt.read_bytes())['inputs_sha256'].items():
            if sha(ROOT/f)!=h: raise ValueError(f)
    verifier=Path(os.environ['ZDR_VERUS'])
    for f,h in tools['tools_sha256'].items():
        if sha(verifier.parent/f)!=h: raise ValueError(f)
    rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
    if sha(rustc)!=tools['rustc_sha256']: raise ValueError('rustc')
    imports={}
    for crate in ['confined_boundary','confined_inference','tokenizer_std_specs']:
        for f in [f'{crate}.vir',f'lib{crate}.rlib']:
            if sha(exports/f)!=lower_pins[f]: raise ValueError(f)
            imports[f]=lower_pins[f]
    endpoint=stager.stage(work/'endpoint',client_extension=approved,extra_modules=[issued])
    endpoint.with_name('issued.rs').write_text(issued.read_text()+'\n'+(handler/'handler.rs').read_text())
    lib=work/'producer/lib.rs'
    shutil.copytree(ROOT/'tee/producer/src',lib.parent)
    stock=lib.read_text()
    # Spell out the pinned extended trait's two inherited ghost defaults on the
    # original uninstrumented producer. No executable body or model relation changes.
    anchor="impl<'a,F:FnMut()->bool> Handler for Producer<'a,F> {"
    if stock.count(anchor)!=1: raise ValueError('producer implementation changed')
    defaults_file=PROOF/'shared-responder-v2/stage_socket_polls.py'
    defaults=defaults_file.read_text()
    for fragment in ["open spec fn callback_decisions(&self)->Seq<bool>{Seq::empty()}",
                     "open spec fn measured(&self,q:Seq<u8>,o:Seq<u8>,c:Completion,tape:Seq<bool>)->bool{true}"]:
        if defaults.count(fragment)!=1: raise ValueError("different inherited model observation")
    stock=stock.replace(anchor,anchor+"""
    open spec fn callback_decisions(&self)->Seq<bool>{Seq::empty()}
    open spec fn measured(&self,q:Seq<u8>,o:Seq<u8>,c:Completion,tape:Seq<bool>)->bool{true}
""")
    lib.write_text(stock+'\npub mod padded_model;\n')
    original=(HERE/'model.rs').read_text()
    article=lib.with_name('padded_model.rs')
    article.write_text(original)
    inputs=[HERE/'check.py',HERE/'model.rs',handler/'evidence.json',lower,STAGE,defaults_file,
        *(p for p in sorted((ROOT/'tee/producer/src').glob('*.rs')))]
    pin={str(p.relative_to(ROOT)):sha(p) for p in inputs}
    def run(crate,source,deps,args):
        cmd=[verifier,'--crate-type','rlib','--crate-name',crate,'--num-threads','1','--triggers-mode','silent',
             '--rlimit','50','-L',f'dependency={exports}','-L',f'dependency={work}','--out-dir',work]
        for name in deps:
            loc=work if name=='padded_endpoint' else exports
            cmd+=['--import',f'{name}={loc}/{name}.vir','--extern',f'{name}={loc}/lib{name}.rlib']
        return subprocess.run([*cmd,*args,source],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=300)
    def positive(crate,source,deps,extra):
        result=run(crate,source,deps,['--no-cheating','--compile',*extra])
        count=re.search(r'^verification results:: (\d+) verified, 0 errors$',result.stdout,re.M)
        if result.returncode or not count: raise RuntimeError(result.stdout[-8000:])
        return int(count[1])
    a=positive('padded_endpoint',endpoint,['confined_boundary'],['--export',work/'padded_endpoint.vir'])
    deps=['tokenizer_std_specs','confined_boundary','confined_inference','padded_endpoint']
    b=positive('confined_producer',lib,deps,[])
    controls=[('substitute_cancellation_status','process','Completion::Cancelled=>response[9]==2','Completion::Cancelled=>response[9]==0'),
              ('substitute_other_model_weights','process','permitted_response(before.weights(),before.shape(),','permitted_response(Seq::empty(),before.shape(),'),
              ('classify_a_failed_seal_as_sent','answer','if ok {','if !ok {')]
    for label,fn,old,new in controls:
        if original.count(old)!=1: raise ValueError(label)
        article.write_text(original.replace(old,new))
        result=run('confined_producer',lib,deps,['--verify-only-module','padded_model','--verify-function',fn])
        if result.returncode!=1 or not re.search(r'^error: (postcondition not satisfied|assertion failed)',result.stdout,re.M):
            raise RuntimeError(label+'\n'+result.stdout[-5000:])
    if any(sha(ROOT/f)!=h for f,h in pin.items()): raise ValueError('source changed during replay')
    return {'strict_verified':{'endpoint':a,'producer':b},'rejected_changes':[c[0] for c in controls],
            'lower_exports_sha256':imports,'inputs_sha256':pin}

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('exports',type=Path)
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(check(cli.parse_args().exports.resolve(),Path(scratch)),indent=2,sort_keys=True))
