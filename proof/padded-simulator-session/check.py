"""Join the private endpoint and traffic activations in one nominal Rust crate."""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
FLIGHTS=PROOF/'padded-simulator-flights'
ACTIVE=PROOF/'padded-simulator-activation'
TRAFFIC=PROOF/'padded-simulator-traffic'
spec=importlib.util.spec_from_file_location('flights_stage',FLIGHTS/'check.py')
prior=importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)
sha=prior.offer.sha


def check(exports,cache,work,focus):
    inputs=[HERE/'check.py']
    assets={}
    parent_pins={}
    for d in [FLIGHTS,ACTIVE,TRAFFIC]:
        receipt=d/'evidence.json'
        parent_pins.update(json.loads(receipt.read_bytes())['inputs_sha256'])
        inputs.append(receipt)
    def validate():
        if any(sha(ROOT/p)!=v for p,v in parent_pins.items()) or any(sha(p)!=v for p,v in assets.items()):
            raise ValueError('input or import changed')
    validate()
    manifest=PROOF/'padded-roster-v2/roster-exports.json'
    assets.update({(exports if 'confined_boundary' in n else cache)/n:v for n,v in json.loads(manifest.read_bytes())['exports'].items()})
    verus=Path(os.environ['ZDR_VERUS']).resolve()
    assets.update({verus.parent/n:v for n,v in json.loads((PROOF/'packet-traffic-privacy/evidence.json').read_bytes())['strict']['tools_sha256'].items()})
    validate()
    src=work/'src'
    src.mkdir()
    inputs+=prior.offer.stage_provider(src)
    for d,names in [(ROOT/'tee/boundary/src',['client','nitro_client']),(FLIGHTS,['flights','operands']),
                    (TRAFFIC,['generator','slots']),(PROOF/'padded-delivery-receipt',['receipt']),
                    (PROOF/'padded-channel-operations',['operations']),(ACTIVE,['activation'])]:
        for name in names:
            path=d/(name+'.rs');shutil.copyfile(path,src/path.name);inputs.append(path)
    path=PROOF/'padded-record/codec.rs';(work/'padded-record').mkdir();shutil.copyfile(path,work/'padded-record/codec.rs');inputs.append(path)
    for module,extra in [('client',PROOF/'issued-responder-flight/accepted.rs'),('server',FLIGHTS/'valid.rs'),
                         ('client',HERE/'client.in'),('activation',HERE/'buffer.in')]:
        with (src/f'{module}.rs').open('a') as sink:sink.write(extra.read_text())
        inputs.append(extra)
    with (src/'flights.rs').open('a') as sink:sink.write('\npub mod session;\n')
    fs=src/'flights';fs.mkdir();shutil.copyfile(HERE/'session.rs',fs/'session.rs');inputs.append(HERE/'session.rs')
    lib=src/'lib.rs'
    lib.write_text('extern crate alloc; pub use confined_boundary::{attestation_acceptance,offer,policy,same_digest,handshake,composition,records};pub mod provider;pub mod preimage;pub mod server;pub mod client;pub mod nitro_client;pub mod flights;pub mod operands;pub mod activation;pub mod generator;pub mod slots;pub mod operations;pub mod receipt;')
    deps=['-L',f'dependency={exports}','-L',f'dependency={cache}']
    for n,stem,d in [('privacy_base','base',cache),('roster','roster',cache),('confined_boundary','confined_boundary',exports)]:
        deps+=['--extern',f'{n}={d}/lib{n}.rlib','--import',f'{n}={d}/{stem}.vir']
    def run(opts):
        return subprocess.run([verus,'--crate-type','lib','--num-threads','1','--rlimit','40','--triggers-mode','silent',*deps,*opts,lib],
                              cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=420)
    good=run(['--verify-only-module','flights::session','--verify-only-module','client'] if focus else ['--no-cheating','--compile'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not count:raise ValueError(good.stdout[-6200:])
    if focus:return int(count[1])
    changes=[('place_responder_on_different_socket','start','op::Responder::enroll(owner,','op::Responder::enroll(owner^1,'),
             ('accept_receipt_from_different_socket','Response::receipt','if owner!=self.wire.session_owner()','if false'),
             ('consume_foreign_request','respond','if owner!=at.wire.session_owner() || !at.wire.session_complete()','if !at.wire.session_complete()'),
             ('reverse_response_role','projected','second_mix::server_keys(r,t.ck2)','second_mix::client_keys(r,t.ck2)')]
    target=fs/'session.rs';original=target.read_text()
    for label,fn,old,new in changes:
        if original.count(old)!=1:raise ValueError(label)
        target.write_text(original.replace(old,new))
        bad=run(['--verify-only-module','flights::session','--verify-function',fn])
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',bad.stdout,re.M):
            raise ValueError(label+'\n'+bad.stdout[-4500:])
        target.write_text(original)
    validate()
    return {'verified':int(count[1]),'rejected_changes':[c[0] for c in changes],
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in inputs}}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]),Path(sys.argv[2]),Path(tmp),'--focus' in sys.argv),indent=2,sort_keys=True))
