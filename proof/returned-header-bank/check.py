"""Check and execute the returned header transition on the original interleaved bank."""
import argparse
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
LEAF='proof/returned-header-bank'
HEADER='proof/issued-header-transfer/evidence.json'
BANK='proof/interleaved-issued-application/evidence.json'
PINS={
    HEADER:'5269699926d0ab1701cea0b04713cb5612076e6d03a5aa1f0235c1899ed4005c',
    BANK:'bd81d8f911e691e536085ee113248a5e6a63ce9e4cc3a595788bfeb80cbe5c0b',
}
COPIED=['dispatch.rs','endpoint.rs','joint.rs','joint_routing.rs','finite_oracle.rs','relay.rs','physical.rs']


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    item=importlib.util.module_from_spec(spec);spec.loader.exec_module(item);return item


def table(directory):
    return {p.name:sha(p) for p in sorted(directory.glob('*.rs'))}


def stage(root,w,v):
    for name,digest in PINS.items():
        if sha(root/name)!=digest:raise ValueError('changed proof '+name)
    h=json.loads((root/HEADER).read_bytes());b=json.loads((root/BANK).read_bytes())
    if h['images']!=b['images'] or h['tools_sha256']!=b['tools_sha256'] or h['rustc_sha256']!=b['rustc_sha256']:
        raise ValueError('incompatible proof parents')
    source=module('returned_source', (root/HEADER).with_name('stage.py'))
    parent=module('returned_slots', (root/BANK).with_name('check.py'))
    entry=source.stage(root,w,v);src=entry.parent
    if table(src)!=h['staged_sha256']:raise ValueError('header stage differs')
    original=w/'original-bank';original.mkdir();parent.stage(root,original)
    if table(original)!=b['staged_sha256']:raise ValueError('bank stage differs')
    for f in COPIED:
        if (src/f).exists() and sha(src/f)!=sha(original/f):raise ValueError('module name collision: '+f)
        shutil.copyfile(original/f,src/f)
    # The existing confined_boundary self-alias lets the original bank call
    # the canonical header/service types in this single crate.
    with (src/'endpoint.rs').open('a') as out:out.write('\n'+(HERE/'bank.rs').read_text())
    shutil.copyfile(HERE/'journal.rs',src/'returned_journal.rs')
    with entry.open('a') as out:out.write('\npub mod joint; pub mod relay; pub mod dispatch; pub mod endpoint; pub mod physical; pub mod returned_journal;\n')
    return entry,h,b


def verify(v,entry,w,args):
    p=subprocess.run([v,'--crate-name','confined_boundary','--crate-type','lib','--num-threads','1','--rlimit','160',
                      '--triggers-mode','silent','-V','spinoff-all','--out-dir',w,*args,entry],cwd=w,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=1200,env=os.environ|{'RUST_MIN_STACK':'67108864'})
    return p.returncode,p.stdout


CONTROLS={
    'accept_stale_installation':('endpoint','endpoint::returned','install','if generation!=self.entry.generation || self.pending.is_none(){return None;}','if self.pending.is_none(){return None;}'),
    'extra_output_on_freeze':('endpoint','endpoint::returned','install','let (cut,out,monitor)=p.session.checkpoint();','let (cut,mut out,monitor)=p.session.checkpoint(); let _=out.write_all(&[0u8]);'),
    'route_return_to_wrong_sibling':('endpoint','endpoint::returned','advance_at','bank[at.0].advance(at.1)','bank[0].advance(at.1)'),
    'forget_terminal_header_failure':('endpoint','endpoint::returned','advance','SessionRound::Failed(io,m)=>Progress::Failed(step,io,m)','SessionRound::Failed(_,_)=>Progress::Quiet'),
    'replace_host_stop_on_finish':('endpoint','endpoint::returned','finish','self.entry.turn::<D>(generation,Phase::Finish(stop))','self.entry.turn::<D>(generation,Phase::Finish(false))'),
    'drop_the_latest_returned_bytes':('returned_journal','returned_journal','accepted_prefix','accepted(log.drop_last())+log.last().accepted','accepted(log.drop_last())'),
}


def controls(entry,w,v):
    results={}
    for label,(file,mod,fun,old,new) in CONTROLS.items():
        path=entry.with_name(file+'.rs');source=path.read_text()
        if source.count(old)!=1:raise ValueError(label+' changed source site')
        path.write_text(source.replace(old,new))
        try:rc,log=verify(v,entry,w,['--verify-only-module',mod,'--verify-function','*'+fun])
        finally:path.write_text(source)
        if not rc or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',log,re.M) or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log) or re.search(r'error\[E|resource limit|timed out|internal error',log,re.I):
            raise ValueError(label+': '+log)
        print('rejected '+label,file=sys.stderr,flush=True);results[label]=mod+'::'+fun
    return results


def privacy(w,v,rustc):
    source=w/'caller.rs'
    head='''extern crate confined_boundary as b;
use b::{composition::Handler,nitro_client::Initiator,noise_nk::Primitives,effects::Io,stream::Raw,header::Monitor,endpoint::returned::Lane};
fn caller<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(row:Lane<P,N,H,I,S,M>) {'''
    def compile(body):
        source.write_text(head+body+'}')
        q=subprocess.run([rustc,'--edition=2021','--crate-type=lib','--extern',f'confined_boundary={w}/libconfined_boundary.rlib',
                          '-L',f'dependency={v.parent}','-L',f'dependency={w}',source],cwd=w,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        return q.returncode,q.stdout
    rc,log=compile('drop(row);')
    if rc:raise ValueError(log)
    checks={'steal_pending_session':('let _=row.pending;','E0616'),'replace_original_slot':('let _=row.entry;','E0616'),
            'duplicate_affine_lane':('let _=row.clone();','E0599')}
    for name,(body,code) in checks.items():
        rc,log=compile(body)
        if not rc or 'error['+code+']' not in log:raise ValueError(name+': '+log)
    return {name:x[1] for name,x in checks.items()}


SCOPE={
    'entry':'Lane::open(Entry::Fresh) -> Session::open -> Session::advance -> Session::checkpoint -> original Cursor::Held -> Entry::turn(Finish)',
    'address':'registered index and generation; the addressed Entry supplies its owner, service, private peer, packet and writer',
    'handoff':'exact writer and recorder values and identical mounted assets; no new IO, public decision or caller-selected quota',
    'header_source':'all previous returned calls concatenated in order equal the old abstract checkpoint row for that owner',
    'siblings':'all nontarget lanes equal before and after; stale generation, out-of-range and duplicate installs cannot consume a ticket',
    'terminal_header_failure':'returns original updated writer and recorder; no Held cell or service continuation',
    'finish':'original bank method and original issued application Resume; original private delivery and receipt premises',
    'observer_scope':'per-owner grouping only; individual raw returns can interleave across owners and inform later choices',
    'requires_faithful_registration_and_io':True,'full_joint_trace_law_proved':False,'shared_law_residual_discharged':False,
    'model_math_reverified':False,'live_hardware_attestations':0,
}


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--root',type=Path,default=HERE.parents[1]);ap.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'));a=ap.parse_args()
    root=a.root.resolve();v=a.verus.resolve()
    with tempfile.TemporaryDirectory(prefix='zdr-returned-bank-') as tmp:
        w=Path(tmp);entry,h,b=stage(root,w,v)
        rc,log=verify(v,entry,w,['--no-cheating'])
        m=re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
        if rc or not m or 'partial verification' in log:raise ValueError(log)
        n=int(m[1]);print(f'complete verified source: {n}',file=sys.stderr,flush=True)
        negative=controls(entry,w,v)
        rc,log=verify(v,entry,w,['--no-verify','--compile'])
        if rc:raise ValueError(log)
        rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
        if sha(rustc)!=h['rustc_sha256']:raise ValueError('changed Rust compiler')
        api=privacy(w,v,rustc)
        ordinary=module('new_returned_fixture',HERE/'runtime.py').fixture(root,w,v)
        inputs={LEAF+'/'+p.name:sha(p) for p in HERE.iterdir() if p.suffix in {'.rs','.py','.md'}}
        for name in [HEADER.replace('evidence.json','stage.py'),HEADER.replace('evidence.json','vectors.rs'),BANK.replace('evidence.json','check.py'),BANK.replace('evidence.json','runtime.py'),BANK.replace('evidence.json','vectors.rs')]:
            inputs[name]=sha(root/name)
        res=dict(schema='returned-header-bank-v1',parents_sha256=PINS,inputs_sha256=inputs,images=h['images'],scope=SCOPE,
                 header_parent_modules=len(h['staged_sha256']),bank_parent_modules=len(b['staged_sha256']),bank_modules_used=COPIED,
                 staged_sha256=table(entry.parent),strict_no_cheating=n,semantic_controls=negative,rust_visibility_controls=api,ordinary=ordinary,
                 rustc_sha256=h['rustc_sha256'],tools_sha256=h['tools_sha256'],production_tree_sha256=h['production_tree_sha256'])
        print(json.dumps(res,indent=2,sort_keys=True))
if __name__=='__main__':main()
