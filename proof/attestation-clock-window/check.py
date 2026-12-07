#!/usr/bin/env python3
"""Verify all-time validity of one original COSE/path witness and replay the pinned AWS sample."""
import argparse
from importlib.util import module_from_spec,spec_from_file_location
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PARENT=ROOT/'proof/offer-qualification'
spec=spec_from_file_location('offer_qualification_checked',PARENT/'check.py')
parent=module_from_spec(spec)
spec.loader.exec_module(parent)
once,sha,capture=parent.once,parent.sha,parent.capture
PIN='8d21edd7bbd64b7c72d54af027a9ff6da094be3918e22310fccf7601f53c87bb'

def add_variant(path,marker,edits):
    source=path.read_text()
    if source.count(marker)!=1 or not source.endswith('\n}\n'):
        raise ValueError('changed final verifier in '+str(path))
    section=source[source.index(marker):-3]
    for old,new in edits:
        section=once(section,old,new)
    path.write_text(source[:-3]+'\n'+section+'\n}\n')

def stage(work):
    if sha(PARENT/'evidence.json')!=PIN:
        raise ValueError('changed offer qualification')
    baseline=json.loads((PARENT/'evidence.json').read_bytes())
    for rel,pin in baseline['inputs_sha256'].items():
        if sha(ROOT/rel)!=pin:raise ValueError('changed parent '+rel)
    lib=parent.stage(work)
    for rel,pin in baseline['staged_boundary_sha256'].items():
        if sha(lib.parent/rel)!=pin:raise ValueError('changed parent stage '+rel)
    q=lib.with_name('offer_qualification.rs')
    q.write_text(once(q.read_text(),'proof fn pcr_injective','pub proof fn pcr_injective'))
    p=lib.with_name('attestation_path.rs')
    add_variant(p,'pub fn verify<',[
        ('pub fn verify<','pub fn verify_window<'),
        ('now:u64)','now:u64,upper:u64)'),
        ('certified(p,root@,leaf_der@,chain@.map(|i:int,b:&[u8]| b@),now,key.bytes())',
         'crate::clock_window::fixed_path(p,root@,leaf_der@,chain@.map(|i:int,b:&[u8]| b@),now,upper,key.bytes())'),
        ('    if chain.len()==0','    if now>upper {return Err(Rejection::Time);}\n    if chain.len()==0'),
        ('invariant 0<chain@.len()<=16','invariant now<=upper,0<chain@.len()<=16'),
        ('&& current(profiles@[j],now) && ca','&& current(profiles@[j],now) && current(profiles@[j],upper) && ca'),
        ('now>cp.not_after','upper>cp.not_after'),('now>lp.not_after','upper>lp.not_after'),
        ('    }\n    Ok(key)','''        assert forall|j:int|0<=j<cs.len() implies current(#[trigger]profiles@[j],upper) by {
            assert(chain@[j]@==cs[j]);assert(current(profiles@[j],upper));
        }
        assert(chain_profiles(p,root@,cs,now,profiles@)
            && (forall|j:int|0<=j<cs.len() ==> current(#[trigger]profiles@[j],upper))
            && certificate_profile(leaf_der@,lp) && current(lp,now) && current(lp,upper)
            && leaf(lp) && link(p,cs.last(),profiles@.last(),leaf_der@,lp) && key.bytes()==point_bytes(leaf_der@,lp));
    }
    Ok(key)''')])
    p=lib.with_name('attestation_acceptance.rs')
    add_variant(p,'pub fn verify<',[
        ('pub fn verify<','pub fn verify_window<'),
        ('bytes:&[u8],now:u64)','bytes:&[u8],now:u64,upper:u64)'),
        ('authenticated(p,root@,bytes@,now,&out)','crate::clock_window::fixed(p,root@,bytes@,now,upper,&out)'),
        ('!cose::fresh_timestamp(v.timestamp,now)','!cose::fresh_timestamp(v.timestamp,now) || !cose::fresh_timestamp(v.timestamp,upper)'),
        ('path::verify(p,root,v.certificate,&v.cabundle,now)','path::verify_window(p,root,v.certificate,&v.cabundle,now,upper)'),
        ('assert(fresh(v.timestamp,now));','assert(fresh(v.timestamp,now) && fresh(v.timestamp,upper));'),
        ('&& path::certified(p,root@,v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),now,key.bytes())',
         '&& fresh(v.timestamp,upper) && crate::clock_window::fixed_path(p,root@,v.certificate@,crate::clock_window::chain(v),now,upper,key.bytes())')])
    shutil.copyfile(HERE/'window.rs',lib.with_name('clock_window.rs'))
    with lib.open('a') as dest:dest.write('\npub mod clock_window;\n')
    return lib

def runtime(work,root):
    # Reuse the locked historical replay project and assert its original result before adding the window probe.
    ordinary=parent.runtime(work,root)
    if ordinary!=json.loads((PARENT/'evidence.json').read_bytes())['archived_aws']:
        raise ValueError('different original archived witness')
    lib=work/'native'
    main=lib/'archive.rs'
    prefix=main.read_text().split('use confined_boundary::{',1)[0]
    if prefix.count('#[path=')!=3:
        raise ValueError('changed original native crypto or config modules')
    main.write_text(once((HERE/'archive.rs').read_text(),'// ORIGINAL_MODULES',prefix))
    capture(['cargo','build','--release','--locked','--offline'],lib)
    out=json.loads(capture([lib/'target/release/archived-offer',parent.AWS/'att_doc_sample.bin'],lib)[1])
    if out['document_sha256']!=ordinary['document_sha256'] or out['root_sha256']!=ordinary['embedded_root_sha256']:
        raise ValueError('different original document or root')
    return out

CONTROLS=[
    ('drop early observer bound','clock_window','fresh_at','requires low<=t<=high,att::fresh(timestamp,low)','requires t<=high,att::fresh(timestamp,low)'),
    ('drop late observer bound','clock_window','fresh_at','requires low<=t<=high,att::fresh(timestamp,low)','requires low<=t,att::fresh(timestamp,low)'),
    ('trust a clock that may go backwards','clock_window','bracketed_read','after<samples.len(),ordered(samples),','after<samples.len(),'),
    ('use unconnected signature authority','clock_window','retimed_path','requires a.primitives==b.primitives,der::certified','requires der::certified'),
    ('drop upper CA validity','attestation_path','verify_window','upper>cp.not_after','now>cp.not_after'),
    ('drop upper leaf validity','attestation_path','verify_window','upper>lp.not_after','now>lp.not_after'),
    ('omit upper COSE freshness','attestation_acceptance','verify_window',' || !cose::fresh_timestamp(v.timestamp,upper)',''),
    ('accept reversed path interval','attestation_path','verify_window','if now>upper {return Err(Rejection::Time);}',''),
    ('replace original offer bytes','clock_window','qualified_at','fixed(p,qual::AWS@,wire.skip(176),low,high,out)','fixed(p,qual::AWS@,wire,low,high,out)'),
    ('omit same output binding','clock_window','qualified_at','out.report_data()==N::digest(preimage::binding_input(&r.challenge,&r.responder_key,\n            &N::digest(preimage::deployment_input(&deployment))))','true'),
]

def semantic(work,v,root):
    out={}
    for name,mod,fn,old,new in CONTROLS:
        path=root.with_name(mod+'.rs');orig=path.read_text()
        path.write_text(once(orig,old,new))
        try:
            rc,log=capture([v,'--num-threads','1','--rlimit','60','--crate-type','lib','--crate-name','confined_boundary',
                '--triggers-mode','silent','--verify-only-module',mod,'--verify-function','*'+fn,root],work,ok=False)
        finally:
            path.write_text(orig)
        diag=sorted(set(re.findall(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied|invariant not satisfied at end of loop body|invariant not satisfied before loop)$',log,re.M)))
        if not rc or not diag or path.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(r'error\[E|rlimit|resource limit|time.?out',log,re.I):
            raise ValueError(name+' did not fail semantically\n'+log)
        out[name]={'theorem':mod+'::'+fn,'diagnostics':diag}
    return out

def positive(work,v,root):
    return parent.strict([v,'--num-threads','1','--rlimit','60','--crate-type','lib','--crate-name','confined_boundary',
                          '--triggers-mode','silent','--no-cheating',root],work)

def report(root,v,verified,negative,archived):
    pins=json.loads((PARENT/'evidence.json').read_bytes())['tools_sha256']
    if any(sha(v.parent/k)!=h for k,h in pins.items()):raise ValueError('different pinned verifier')
    inputs=[Path(__file__),HERE/'archive.rs',HERE/'window.rs',HERE/'README.md',PARENT/'check.py',parent.AWS/'provenance.json',
            parent.AWS/'att_doc_sample.bin',parent.DER,parent.NATIVE,parent.HELPER]
    return {'schema':1,'parents_sha256':{str((PARENT/'evidence.json').relative_to(ROOT)):PIN},
            'tools_sha256':pins,'strict_boundary_and_interval':verified,'semantic_controls':negative,'immutable_aws_replay':archived,
            'inputs_sha256':{str(p.resolve().relative_to(ROOT)):sha(p) for p in inputs},
            'staged_boundary_sha256':{str(p.relative_to(root.parent)):sha(p) for p in sorted(root.parent.rglob('*.rs'))}}

def run(work,v):
    root=stage(work)
    return report(root,v,positive(work,v,root),semantic(work,v,root),runtime(work,root))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('source scripts/env.sh or provide --verus')
    with tempfile.TemporaryDirectory(prefix='attestation-clock-window-') as work:
        out=run(Path(work),args.verus.resolve())
    print(json.dumps(out,sort_keys=True,indent=2))
