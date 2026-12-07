"""Verify one restricted port for all reached phases of a padded application row."""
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
PROOF = HERE.parent
ROOT = PROOF.parent
JOINT = PROOF / 'padded-joint-schedule'


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def stage(boundary, roster, work):
    deps, inputs, artifacts = runpy.run_path(str(JOINT/'check.py'))['stage'](boundary, roster, work)
    receipts=[PROOF/n/'evidence.json' for n in ['padded-simulator-dispatch','padded-simulator-flights','padded-simulator-activation','padded-simulator-traffic']]
    for receipt in receipts:
        for name,pin in json.loads(receipt.read_bytes())['inputs_sha256'].items():
            if digest(ROOT/name)!=pin:raise ValueError(name)
    src = work/'src'
    lib = src/'lib.rs'
    env = PROOF/'ideal-attestation/joint_environment.rs'
    game = PROOF/'ideal-attestation/joint_game.rs'
    text = lib.read_text()
    if text.count(str(env)) != 1:
        raise ValueError('joint game module')
    lib.write_text(text.replace(str(env), str(game)))
    inputs.extend([*receipts,game,PROOF/'ideal-attestation/joint_routing.rs',HERE/'check.py'])
    modules=[JOINT/'application.rs',JOINT/'ideal.rs',PROOF/'shared-responder-v2/forward.rs',JOINT/'network_ideal.rs',
             PROOF/'padded-simulator-reader/reader.rs',PROOF/'padded-simulator-reader/rows.rs',JOINT/'population.rs',PROOF/'padded-simulator-offer/offer.rs',PROOF/'padded-simulator-dispatch/dispatch.rs',HERE/'port.rs']
    for path in modules:
        module='offer_buffer' if path.name=='offer.rs' else path.stem
        shutil.copyfile(path,src/(module+'.rs'))
        with lib.open('a') as out:out.write(f'pub mod {module};\n')
        inputs.append(path)
    lock=PROOF/'shared-responder-v2/late-private-qualified-exports.json'
    inputs.append(lock)
    for crate in ['issued_outputs','issued_inputs','query_driver','wire_origin','application_frame']:
        for name,flag in [(crate+'.vir','--import'),('lib'+crate+'.rlib','--extern')]:
            path=boundary/name
            if digest(path)!=json.loads(lock.read_bytes())[name]:raise ValueError(name)
            deps.extend([flag,f'{crate}={path}'])
            artifacts[path]=digest(path)
    relay=PROOF/'padded-simulator-offer/relay.rs'
    shutil.copyfile(relay,src/'offer_relay.rs');inputs.append(relay)
    with lib.open('a') as out:out.write('pub mod offer_relay;\n')
    offer_stage=PROOF/'padded-simulator-offer/check.py'
    inputs.extend(runpy.run_path(str(offer_stage))['stage_provider'](src))
    inputs.append(offer_stage)
    for name in ['client','nitro_client']:
        path=ROOT/'tee/boundary/src'/f'{name}.rs'
        shutil.copyfile(path,src/path.name)
        inputs.append(path)
    flights=PROOF/'padded-simulator-flights'
    for name,addition in [('server',flights/'valid.rs'),('client',PROOF/'issued-responder-flight/accepted.rs')]:
        with (src/(name+'.rs')).open('a') as out:out.write(addition.read_text())
        inputs.append(addition)
    for path in [flights/'flights.rs',flights/'network.rs',flights/'operands.rs',PROOF/'padded-simulator-traffic/slots.rs',
                 PROOF/'padded-simulator-traffic/generator.rs',PROOF/'padded-simulator-activation/activation.rs',
                 PROOF/'padded-channel-operations/operations.rs',PROOF/'padded-delivery-receipt/receipt.rs']:
        shutil.copyfile(path,src/path.name)
        with lib.open('a') as out:out.write('pub mod '+path.stem+';\n')
        inputs.append(path)
    (work/'padded-record').mkdir()
    codec=PROOF/'padded-record/codec.rs'
    shutil.copyfile(codec,work/'padded-record/codec.rs');inputs.append(codec)
    with (src/'activation.rs').open('a') as out:out.write((HERE/'accessor.rs').read_text())
    inputs.append(HERE/'accessor.rs')
    with lib.open('a') as out:
        out.write('extern crate alloc;pub use confined_boundary::{attestation_acceptance,offer,policy,same_digest,handshake,composition,records};pub mod provider;pub mod preimage;pub mod server;pub mod client;pub mod nitro_client;\n')
    return deps,inputs,artifacts


def check(boundary,roster,work,focus):
    deps,inputs,artifacts=stage(boundary,roster,work)
    src=work/"src";lib=src/"lib.rs"
    pins = {str(p.relative_to(ROOT)):digest(p) for p in inputs}
    def verify(opts):
        return subprocess.run([os.environ['ZDR_VERUS'],'--crate-type','lib','--num-threads','1','--rlimit','30',
                               '--triggers-mode','silent',*deps,*opts,lib],cwd=work,text=True,capture_output=True,timeout=360)
    good = verify(['--verify-only-module','port'] if focus else ['--no-cheating','--compile'])
    tally = re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not tally:
        raise ValueError(good.stdout+good.stderr)
    if focus:
        return int(tally[1])
    file=src/'port.rs';orig=file.read_text()
    controls=[
        ('accept_crossed_tag','rejected','if key==k=>match p','if true=>match p'),
        ('allow_truncating_budget_cast','representable',' || q.budget>usize::MAX',''),
        ('repeat_wrong_application_offset','app','!b.at(k.offset)','false'),
        ('restart_fragment_at_zero','source_slot','let rest=b.skip(k.offset as int);','let rest=b;'),
        ('skip_live_eof_probe','live_probe','net::Net::Read(q)=>match query(m.0,q)','net::Net::Read(q) if reader::known(m.0,q).is_some()=>None,net::Net::Read(q)=>match query(m.0,q)'),
    ]
    for name,fn,old,new in controls:
        if orig.count(old)!=1:
            raise ValueError(name)
        file.write_text(orig.replace(old,new))
        bad=verify(['--verify-only-module','port','--verify-function',fn])
        report=bad.stdout+bad.stderr
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)',report,re.M) or re.search(r'resource limit|timed out|internal error|error\[E',report,re.I):
            raise ValueError(name+report)
    if any(digest(ROOT/k)!=v for k,v in pins.items()) or any(digest(p)!=v for p,v in artifacts.items()):
        raise ValueError('inputs changed during verification')
    return {'verified':int(tally[1]),'rejected_changes':[r[0] for r in controls],'inputs_sha256':pins}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(tmp),'--focus' in sys.argv),indent=2,sort_keys=True))
