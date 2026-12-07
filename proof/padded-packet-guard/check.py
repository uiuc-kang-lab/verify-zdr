"""Qualify a fixed-width specialization of the six-channel packet guard alongside its legacy sibling."""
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

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
BASE=PROOF/'packet-uniform-size-guard'
spec=importlib.util.spec_from_file_location('uniform_guard_staging',BASE/'stage_guard.py')
stage=importlib.util.module_from_spec(spec)
spec.loader.exec_module(stage)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def once(text,before,after):
    if text.count(before)!=1:
        raise ValueError(before)
    return text.replace(before,after)


def adapt():
    s=(BASE/'guard.rs').read_text()
    s=once(s,'mod uniform','mod padded_uniform')
    send={'InitiatorSend':(9,16401,16405),'ResponderSend':(10,61450,61454)}
    recv={'ResponderReceive':16421,'InitiatorReceive':61470}
    for channel,(floor,ceil,width) in send.items():
        s=once(s,f'{floor}<=n<={ceil}',f'n=={width}')
        s=once(s,f'{floor}<=data.first.len() && data.first.len()<={ceil}',f'data.first.len()=={width}')
    s=once(s,'        _=>size_ok(ch,n),',''.join(f'        Input::{c}=>n=={v},\n' for c,v in recv.items())+'        _=>size_ok(ch,n),')
    s=once(s,'        _=>candidate_fits(ch,data),',''.join(f'        Input::{c}=>data.first.len()=={v},\n' for c,v in recv.items())+'        _=>candidate_fits(ch,data),')
    s=once(s,'        _=>admissible(w),','''        Input::ResponderReceive|Input::InitiatorReceive=>w.body matches Value::Receive(_,v) && fits(w.call.channel,v.len()),
        _=>admissible(w),''')
    return s


def check(exports,work):
    receipts=[BASE/'evidence.json',PROOF/'padded-channel-operations/evidence.json',PROOF/'padded-packet-submission/evidence.json']
    for path in receipts:
        doc=json.loads(path.read_bytes())
        for name,want in doc.get('inputs_sha256',doc.get('source_sha256',{})).items():
            if digest(ROOT/name)!=want:
                raise ValueError(name)
    pins=json.loads(receipts[-1].read_bytes())
    verifier=Path(os.environ['ZDR_VERUS'])
    for folder,hashes in [(exports,pins['confined_boundary_exports']),(verifier.parent,pins['tools_sha256'])]:
        for name,want in hashes.items():
            if digest(folder/name)!=want:
                raise ValueError(name)
    lib=stage.guarded(work,ROOT)
    for name,rel in [('operations','padded-channel-operations/operations.rs'),('submission','padded-packet-submission/submission.rs')]:
        shutil.copyfile(PROOF/rel,lib.with_name(name+'.rs'))
    codec=work/'padded-record'
    codec.mkdir()
    shutil.copyfile(PROOF/'padded-record/codec.rs',codec/'codec.rs')
    article=HERE/'association.rs'
    shutil.copyfile(article,lib.with_name('association.rs'))
    prefix=once(once((BASE/'prefix.rs').read_text(),'pub mod prefixes','pub mod padded_prefixes'),
                'use super::uniform::checked','use super::padded_uniform::checked')
    prefix=once(prefix,'use super::uniform::{safe,all,cuts}','use super::padded_uniform::{safe,all,cuts}')
    original=lib.read_text()+'\n'+adapt()+'\n'+prefix+'\npub mod operations; pub mod submission; pub mod association;\n'
    lib.write_text(original)
    flags=[verifier,'--num-threads','1','--rlimit','100','--triggers-mode','silent','--crate-type','rlib',
           '--crate-name','driver_guard','--import',f'confined_boundary={exports}/confined_boundary.vir',
           '--extern',f'confined_boundary={exports}/libconfined_boundary.rlib','--out-dir',work]
    def run(extra):
        return subprocess.run([*flags,*extra,lib],cwd=work,text=True,capture_output=True,timeout=600)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'verification results:: (\d+) verified, 0 errors',good.stdout)
    if good.returncode or not count:
        raise RuntimeError(good.stdout+good.stderr)
    fixture=(BASE/'vectors.rs').read_text()
    fixture=once(fixture,'prefixes::{execute,Caller},source_dummy::{Role,from_length}',
                 'padded_prefixes::{execute,Caller},submission::{Direction,dummy}')
    for before,after in [('(9,16401)','(16405,16405)'),('(10,61450)','(61454,61454)'),
                         ('(26,61466)','(61470,61470)'),('(25,16417)','(16421,16421)'),
                         ('Role::Request','Direction::Initiator'),('Role::Response','Direction::Responder'),
                         ('let dummy=from_length(role,r.1);','let dummy=dummy(role,if ch==InitiatorSend{16392}else{61440});'),
                         ('assert_eq!(dummy[0],','assert_eq!(dummy[4],')]:
        fixture=once(fixture,before,after)
    # The IR-exporting compiler retains trait method slots for the logical
    # projections. The executable loop calls only choose and observe.
    fixture=once(fixture,'    type Local=();','''    type Local=();
    fn local(&self) {unreachable!()}
    fn plan()->driver_guard::padded_prefixes::Plan<()> {unreachable!()}
    fn react()->driver_guard::padded_prefixes::React<()> {unreachable!()}''')
    fixture_path=work/'examples.rs'
    fixture_path.write_text(fixture)
    exe=work/'examples'
    rustc=subprocess.check_output(['rustup','which','rustc'],text=True).strip()
    if digest(Path(rustc))!=pins['rustc_sha256']: raise ValueError('rustc')
    compiled=subprocess.run([rustc,'--edition=2021','-L',f'dependency={verifier.parent}','-L',f'dependency={exports}',
        '--extern',f'driver_guard={work}/libdriver_guard.rlib',fixture_path,'-o',exe],cwd=work,text=True,capture_output=True)
    if compiled.returncode: raise RuntimeError(compiled.stderr)
    trials=subprocess.check_output([exe],cwd=work,text=True).splitlines()
    if trials!=['primary false 11 10 8 2','tight false 9 0 0 0','primary true 11 10 3 7','tight true 9 5 0 5']:
        raise ValueError(trials)
    controls={'allow_short_ciphertext':('Input::ResponderReceive=>data.first.len()==16421','Input::ResponderReceive=>data.first.len()>=16420'),
              'use_legacy_response_limit':('Input::ResponderSend=>data.first.len()==61454','Input::ResponderSend=>data.first.len()<=61450')}
    for name,(before,after) in controls.items():
        lib.write_text(once(original,before,after))
        bad=run(['--verify-only-module','padded_uniform','--verify-function','within'])
        if bad.returncode!=1 or 'error: postcondition not satisfied' not in bad.stderr:
            raise RuntimeError(name+bad.stdout+bad.stderr)
    paths=[HERE/'check.py',article,*receipts]
    return {'verified':int(count[1]),'rejected_changes':list(controls),
            'native_cases':trials,'one_byte_boundary_controls_per_arm':12,
            'staged_driver_sha256':hashlib.sha256(original.encode()).hexdigest(),
            'staged_inputs_sha256':{p.name:digest(p) for p in [lib.with_name('query_driver.rs'),
                 lib.with_name('packet_environment_arguments.rs'),lib.with_name('witness.rs'),fixture_path]},
            'inputs_sha256':{str(p.relative_to(ROOT)):digest(p) for p in paths}}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(work)),sort_keys=True,indent=2))
