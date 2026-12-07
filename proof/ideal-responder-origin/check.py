"""Check protected endpoint provenance and its erasure from the two-interface game."""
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

HERE = Path(__file__).resolve().parent
LEAF = 'proof/ideal-responder-origin'
SERVICE = 'proof/transparent-issued-service/evidence.json'
HISTORY = 'proof/ideal-attestation/causal_round_loss_evidence.json'
GAME = 'proof/ideal-attestation/joint_environment.rs'
SPEC = 'assurance/security-experiment.md'
PARENTS = {
    SERVICE: 'aa2e299163954983ccd8f500c0807e94f8b43a250b10f53b4ae94eebc62fd623',
    HISTORY: '8b93ac659a2e47086f1ee4ee06d49e99a05a98a6bccfe6a2e61938ca5da967b2',
}
PINS = {
    GAME: '0f0f378236c74bb1b252ac400ad2adf51e831e5a5d3726729c355832380a0131',
    SPEC: '33d9b9b5f6d37de523eea65d0c4211c25aa4d55a51ac637ca22d5b25b1d083a9',
}
MODULES = {'book':'responder_book','public':'responder_public','history':'resource_history'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parent_checker(root):
    spec = importlib.util.spec_from_file_location('origin_transparent_service', (root / SERVICE).with_name('check.py'))
    ret = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ret)
    return ret


def install(entry, root):
    source = (root / GAME).read_text()
    start=source.index('pub type Bytes =')
    stop=source.index('pub enum Difference')
    dest=entry.parent
    (dest/'resource_joint.rs').write_text('use vstd::prelude::*;\nverus!{\n'+source[start:stop]+'}\n')
    for name,mod in MODULES.items():
        shutil.copyfile(HERE/(name+'.rs'),dest/(mod+'.rs'))


def stage(root,work,v):
    for name,digest in {**PARENTS,**PINS}.items():
        if sha(root/name)!=digest:
            raise ValueError('changed '+name)
    parent=json.loads((root/SERVICE).read_bytes())
    entry,_=parent_checker(root).stage(root,work,v)
    if {p.name:sha(p) for p in entry.parent.glob('*.rs')}!=parent['staged_sha256']:
        raise ValueError('production service stage changed')
    install(entry,root)
    entry.write_text(entry.read_text()+'\n'+'\n'.join('pub mod '+s+';' for s in [*MODULES.values(),'resource_joint'])+'\n')
    return entry,parent


def ordinary(root, w, library, v):
    path=(root/SERVICE).with_name('runtime.py')
    loader=importlib.util.spec_from_file_location('origin_service_fixture',path)
    runtime=importlib.util.module_from_spec(loader)
    loader.loader.exec_module(runtime)
    template=(root/SERVICE).with_name('vectors.rs').read_text()
    if template.count('fn main(){')!=1:
        raise ValueError('ordinary fixture entry changed')
    runtime.HERE=w/'templates'
    runtime.HERE.mkdir()
    (runtime.HERE/'vectors.rs').write_text(template.replace('fn main(){','fn main(){\n    origin_cases();')+'\n'+(HERE/'vectors.rs').read_text())
    pre=runtime.build(root,w/'fixture',library,v)
    return {'repeat_runs':pre['repeat_runs'],'empty_operation_marks':5,'unbacked_relay':False,
            'factory_call_owners':[3,3,3,3],'factory_return_owners':[None,42,3,3],
            'entered_slot_order':[1,0,2],'last_slot_provision':'late external admission',
            'entered_outcome':'stopped before the challenge read','new_network_connections':0,
            'new_approved_attestations':0}


def visibility(w,v,rustc):
    prefix='extern crate confined_boundary as b; use b::responder_book::{Port,Factory,Endpoint};\n'
    args=[rustc,'--edition=2021','--crate-type=lib','--extern',f'confined_boundary={w}/libconfined_boundary.rlib',
          '-L',f'dependency={v.parent}','-L',f'dependency={w}',w/'client.rs']
    def compile(code):
        (w/'client.rs').write_text(prefix+code)
        p=subprocess.run(args,cwd=w,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        return p.returncode,p.stdout
    ok='fn request<T:Endpoint,F:Factory<T>>(p:&mut Port<T,F>){let _=p.request(41,17);}'
    rc,log=compile(ok)
    if rc:raise ValueError(log)
    bad={
        'direct_public_inventory_access':('fn get<T:Endpoint,F:Factory<T>>(p:Port<T,F>){let _=p.book;}','E0616'),
        'mount_a_public_address_as_endpoint':('fn mount<T:Endpoint,F:Factory<T>>(p:&mut Port<T,F>,i:usize){let _=p.admit_external(i);}','E0308'),
        'spend_single_affine_provision_twice':('fn mount<T:Endpoint,F:Factory<T>>(p:&mut Port<T,F>,c:T){let _=p.admit_external(c);let _=p.admit_external(c);}','E0382'),
    }
    for name,(body,code) in bad.items():
        rc,log=compile(body)
        if not rc or ('error['+code+']') not in log:raise ValueError(name+': '+log)
    return {name:v[1] for name,v in bad.items()}


CONTROLS = {
    'foreign_address_queries_installed_factory':('responder_book','request','if x.0!=address{return None;}','if false{return None;}'),
    'foreign_factory_return_creates_same_owner_slot':('responder_book','request','if t.where_at()!=owner{return None;}','if false{return None;}'),
    'charge_factory_return_to_next_call':('responder_book','request','self.book.insert(t,Ghost(Origin::Factory(address,number)))','self.book.insert(t,Ghost(Origin::Factory(address,number+1)))'),
    'record_stop_on_another_slot':('responder_book','relay','push(Use{slot:index,owner,origin:initial.dir','push(Use{slot:0,owner,origin:initial.dir'),
    'grant_alias_of_already_used_occurrence':('responder_book','realized_occurrences','forall|i:int,j:int| 0<=i<j<at.len() ==> #[trigger] at[i]!=#[trigger] at[j],','true,'),
    'claim_factory_return_on_missing_factory':('responder_public','act','None=>Effect::NoFactoryReturn,Some(s)','None=>Effect::Allocated(0),Some(s)'),
    'publish_resource_activation_without_an_origin':('resource_history','public_erasure','s.1+public::empty_word(decode(s.0,a,d,l,t))','s.1+public::empty_word(decode(s.0,a,d,l,t)).push(Effect::Entered(crate::transparent_driver::End::Matched))'),
}


def rejection(entry,w,v,root):
    previous=parent_checker(root)
    results={}
    for name,(mod,function,before,after) in CONTROLS.items():
        path=entry.with_name(mod+'.rs')
        source=path.read_text()
        path.write_text(previous.once(source,before,after))
        try:
            rc,log=previous.invoke(v,entry,w,['--verify-only-module',mod,'--verify-function','*'+function])
        finally:
            path.write_text(source)
        if (not rc or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',log,re.M)
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
                or re.search(r'error\[E|resource limit|timed out|internal error',log,re.I)):
            raise ValueError(name+': '+log)
        results[name]=mod+'::'+function
        print('rejected '+name,file=sys.stderr,flush=True)
    return results


SCOPE = {
    'entry':'responder_book::Port::relay -> transparent_driver::run',
    'physical_occurrence':'distinct consumed registered slot with same owner and actual returned End',
    'birth':'supplied affine Local<Seed,..> or same-owner successful return from an installed factory',
    'address_assumption':'all slot and factory addresses may be known, guessed, repeated or aliased',
    'prefix_theorems':['responder_book::realized_occurrences','responder_public::replay'],
    'prefix_budget':'consumed before + entered in prefix <= slots before + successful allocations in prefix',
    'realized_budget':'distinct occurrence matches <= allocated slots <= successful direct admissions + calls to installed factory',
    'stops_charge_one_slot':True,'wrong_owner_or_spent_slot_enters':False,
    'matched_witness':'authorized offer return, same-owner retained transport and authentic application call under inherited service contracts',
    'ideal_operations':['Start','Connect','Submit','Complete','Stop/Dispose'],
    'game':'joint_environment::ideal, advance, run; original public and private histories and unaudited terminal state preserved',
    'quantifier':'all finite coin tapes, initial histories, hosts, private adaptive environments, proposals, functionalities, publishers and public command decoders in the typed interface',
    'rootless_result':'no trusted allocation or service entry, with unchanged ordinary published bytes and private deliveries',
    'authority_binding':'the enrolled provider, issuer and protected handler must implement the selected deployment contracts; type construction alone does not attest them',
    'enforcement':'closed safe router, complete inventory of reachable authorized sources and no ambient trusted dispatch outside it',
    'issuer_factory_granted_by_v1':False,'ambient_reachable_service_forbidden_by_v1':False,
    'setup_in_both_experiments_proved':False,'hidden_audit_is_an_observation':False,
    'public_distinguishing_advantage':None,'deployment_probability':None,
}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',type=Path,default=HERE.parents[1])
    ap.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    a=ap.parse_args()
    v=a.verus.resolve();root=a.root.resolve();previous=parent_checker(root)
    with tempfile.TemporaryDirectory(prefix='zdr-ideal-responder-origin-') as tmp:
        w=Path(tmp);entry,parent=stage(root,w,v)
        rc,log=previous.invoke(v,entry,w,['--no-cheating'])
        match=re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
        if rc or not match or 'partial verification' in log:raise ValueError(log)
        count=int(match[1]);print(f'whole verified crate: {count}',file=sys.stderr,flush=True)
        controls=rejection(entry,w,v,root)
        rc,log=previous.invoke(v,entry,w,['--no-verify','--compile'])
        if rc or not (w/'libconfined_boundary.rlib').is_file():raise ValueError(log)
        rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
        if sha(rustc)!=parent['rustc_sha256']:raise ValueError('changed Rust compiler')
        api=visibility(w,v,rustc)
        sample=ordinary(root,w,w/'libconfined_boundary.rlib',v)
        inputs={LEAF+'/'+p.name:sha(p) for p in sorted(HERE.iterdir()) if p.suffix in {'.rs','.py','.md'}}
        for name in ['check.py','runtime.py','vectors.rs']:
            path=(root/SERVICE).with_name(name)
            inputs[str(path.relative_to(root))]=sha(path)
        res=dict(schema='ideal-responder-origin-v1',parents_sha256=PARENTS,scope=SCOPE,images=parent['images'],
                 inputs_sha256={**PINS,**inputs},tools_sha256=parent['tools_sha256'],
                 production_tree_sha256=parent['production_tree_sha256'],rustc_sha256=sha(rustc),
                 staged_sha256={p.name:sha(p) for p in sorted(entry.parent.glob('*.rs'))},
                 strict_no_cheating=count,semantic_controls=controls,rust_visibility_controls=api,ordinary=sample)
        print(json.dumps(res,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
