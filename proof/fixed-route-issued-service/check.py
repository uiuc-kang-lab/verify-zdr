"""Check the single configured relay, measured-provider lineage and public-round accounting."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from stage import HERE, NORM, ORIGIN, ORIGIN_SHA, SERVICE, module, one, sha, stage

LEAF='proof/fixed-route-issued-service'
CONTROLS={
    'replace_enrolled_measurement_with_empty':('bridge','issue','crate::route_contract::from_mount(h,backend)','crate::route_contract::from_mount(h,backend) && h.returned().issue.measurement==Seq::<u8>::empty()'),
    'discard_supplied_device_before_registration':('fixed_route','provision','let _=b.admit(cap);','let _=cap;'),
    'call_after_public_stop':('fixed_route','step','if self.halted{return Outcome::Halted;}','if false{return Outcome::Halted;}'),
    'skip_attempt_charge_on_refusal':('fixed_route','step','self.credit-=1;','self.credit-=0;'),
    'route_another_owner':('fixed_route','step','self.port.relay(0,owner,policy)','self.port.relay(0,0,policy)'),
    'require_completed_receipt_on_early_stop':('transparent_driver','run','closed.output().skip(p.output().len() as int),end==End::Matched))','closed.output().skip(p.output().len() as int),true))'),
    'reenter_a_consumed_mounted_service':('fixed_round','dispatch','live:if k is Enter{None}else{s.live}','live:s.live'),
    'change_the_ordinary_private_delivery':('fixed_round','round_correspondence','x.2==f(s,u,a,d,k).2','x.2==y.2'),
}

def runtime(root,w,lib,v):
    runtime=module((root/SERVICE).with_name('runtime.py'),'fixed_remote_fixture')
    original=(root/SERVICE).with_name('vectors.rs').read_text()
    runtime.HERE=w/'templates';runtime.HERE.mkdir()
    (runtime.HERE/'vectors.rs').write_text(one(original,'fn main(){','fn main(){\n    route_cases();')+'\n'+(HERE/'vectors.rs').read_text())
    pre=runtime.build(root,w/'fixture',lib,v)
    return {'repeat_runs':pre['repeat_runs'],'direct_service_cases':7,'complete_receipt_cases':1,
            'control_cases':['unprovided','foreign owner then exhausted','wait then permanently stopped'],
            'public_handler_called_on_receipt_cases':3,'approved_attestations':0,'external_connections':0,
            'origin':'sole supplied fixture provider, original Snow peer, invalid evidence marker'}


def privacy(w,v,rustc):
    src=w/'client.rs'
    prefix='extern crate confined_boundary as b;use b::{fixed_route::Route,responder_book::Endpoint};\n'
    args=[rustc,'--edition=2021','--crate-type=lib','--extern',f'confined_boundary={w}/libconfined_boundary.rlib',
          '-L',f'dependency={v.parent}','-L',f'dependency={w}',src]
    def run(body):
        src.write_text(prefix+body);p=subprocess.run(args,cwd=w,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        return p.returncode,p.stdout
    rc,log=run('pub fn empty<T:Endpoint>() -> Route<T> {Route::unavailable(1)}')
    if rc:raise ValueError(log)
    cases={'unseal_port':('let _=r.port;','E0616'),'revive_stopped_route':('r.halted=false;','E0616'),
           'replenish_credit':('r.credit=9;','E0616'),'duplicate_route':('let _=r.clone();','E0599')}
    for name,(body,err) in cases.items():
        rc,log=run('fn read<T:Endpoint>(mut r:Route<T>){'+body+'}')
        if not rc or 'error['+err+']' not in log:raise ValueError(name+': '+log)
    return {name:vals[1] for name,vals in cases.items()}


def reject(w,entry,invoke,v):
    ret={}
    for name,(mod,func,old,new) in CONTROLS.items():
        path=entry.with_name(mod+'.rs');original=path.read_text();path.write_text(one(original,old,new))
        try:rc,log=invoke(v,entry,w,['--verify-only-module',mod,'--verify-function','*'+func])
        finally:path.write_text(original)
        if (not rc or not re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)',log,re.M)
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
                or re.search(r'error\[E|resource limit|timed out|internal error',log,re.I)):
            raise ValueError(name+': '+log)
        ret[name]=mod+'::'+func
        print('rejected '+name,file=sys.stderr,flush=True)
    return ret


SCOPE={
    'entry':'fixed_route::provision -> bridge::enroll -> Setup::admit; fixed_round::dispatch -> Route::step -> Port::relay -> transparent_driver::run',
    'configured_route':'one preconfigured in-memory public port; no factory, registration request or address lookup',
    'issuer_identification':['prior issuer history','measurement bytes','deployment[4]','request limit','response limit','owner','actual received challenge'],
    'public_input':['Wait','Stop','Forward(owner)'],'credits':'one charged addressed forward including failed, foreign and spent attempts; zero before endpoint work',
    'active_terminal':'actual owner, retained handler and IO; closed on every service return including stop/refusal',
    'matched':'complete authenticated protected call, issued same returned responder, exact framed response and receipt on mounted IO',
    'late_stop':'complete protected call and ciphertext; no receipt required',
    'receipt_refusal':'same issued provider and genuine protected call; original full expected receipt input differs',
    'unequal_backing':'same public directive produces equal physical entry indicators iff the two live, managed, credited owner predicates agree at that directive',
    'round':'same publisher permitted inputs; preserved ordinary public and private histories; exact hidden reachability and debits on every finite cut',
    'maximum_service_entries':1,'maximum_policy_callbacks_per_entry':4,
    'route_resource_added_to_functionality':False,'requires_preexisting_legal_provider_in_each_experiment':True,
    'includes_private_client_output_in_control':False,'funds_full_v1_budget':False,
    'authorized_live_issuer_demonstrated':False,'public_byte_law_equivalence':False,'deployment_probability':None,
}


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--root',type=Path,default=HERE.parents[1]);a.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    a=a.parse_args();root=a.root.resolve();v=a.verus.resolve()
    parent=module((root/ORIGIN).with_name('check.py'),'fixed_route_router')
    invoke=parent.parent_checker(root).invoke
    with tempfile.TemporaryDirectory(prefix='zdr-fixed-route-') as tmp:
        w=Path(tmp);entry,receipt=stage(root,w,v)
        rc,log=invoke(v,entry,w,['--no-cheating'])
        m=re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
        if rc or not m or 'partial verification' in log:raise ValueError(log)
        n=int(m[1]);print(f'strict complete boundary: {n}',file=sys.stderr,flush=True)
        tests=reject(w,entry,invoke,v)
        rc,log=invoke(v,entry,w,['--no-verify','--compile'])
        if rc:raise ValueError(log)
        rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
        if sha(rustc)!=receipt['rustc_sha256']:raise ValueError('changed Rust compiler')
        api=privacy(w,v,rustc);ordinary=runtime(root,w,w/'libconfined_boundary.rlib',v)
        local={LEAF+'/'+p.name:sha(p) for p in HERE.iterdir() if p.suffix in {'.py','.rs','.md'}}
        for name in [NORM,ORIGIN.replace('evidence.json','check.py'),SERVICE.replace('evidence.json','runtime.py'),SERVICE.replace('evidence.json','vectors.rs')]:
            local[name]=sha(root/name)
        res=dict(schema='fixed-route-issued-service-v1',parents_sha256={ORIGIN:ORIGIN_SHA,SERVICE:sha(root/SERVICE)},
                 inputs_sha256=local,images=receipt['images'],scope=SCOPE,staged_sha256={p.name:sha(p) for p in sorted(entry.parent.glob('*.rs'))},
                 tools_sha256=receipt['tools_sha256'],rustc_sha256=sha(rustc),production_tree_sha256=receipt['production_tree_sha256'],
                 strict_no_cheating=n,semantic_controls=tests,rust_visibility_controls=api,ordinary=ordinary)
        print(json.dumps(res,indent=2,sort_keys=True))
if __name__=='__main__':main()
