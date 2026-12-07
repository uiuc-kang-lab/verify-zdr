#!/usr/bin/env python3
"""Check adaptive trusted-client challenge exposure on the issuer-origin visit ledger."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import check_issuer_offer_origin as issuer
from client_challenge_vectors import cases

HERE,ROOT=issuer.HERE,issuer.ROOT
NATIVE=ROOT/'proof/client-entropy'
ARTICLE=HERE/'client_challenge_exposure.rs'
KERNEL=HERE/'client_challenge_cardinality.rs'
FIXTURE=HERE/'client_challenge_fixture.rs'
VECTORS=HERE/'client_challenge_vectors.py'
LINUX=NATIVE/'evidence.json'
SAMPLING=NATIVE/'sampling-evidence.json'
ORIGIN=HERE/'issuer_offer_origin_evidence.json'
PINS={LINUX:'e3593e3fa10aee975499a1a9bdc4ffcb2f8f6327f9c391ddda9acc17a6ec0ce2',
      SAMPLING:'71f1869bea8b73f3c600986950c78f7fe75c1044dd4388013a20460c460b8310',
      ORIGIN:'8ab8ed53bc9f5cc85c3c293b156f00f5c4b37141d3d4672d77b71b74098271e9'}
CHANNEL=ROOT/'tee/src/channel.rs'
PROTOCOL=ROOT/'tee/nitro/src/protocol.rs'
PKT=issuer.packet

def references(v):
    p=issuer.parents(v)
    for f,h in PINS.items():
        PKT.checked(f,h)
    linux,sampling,origin=(json.loads(f.read_bytes()) for f in (LINUX,SAMPLING,ORIGIN))
    for f,h in linux['inputs'].items():PKT.checked(NATIVE/f,h)
    for f,h in sampling['inputs'].items():PKT.checked(ROOT/f,h)
    for g in ('inputs_sha256','parents_sha256'):
        for f,h in origin[g].items():PKT.checked(ROOT/f,h)
    for n,h in origin['tools_sha256'].items():PKT.checked(v.parent/n,h)
    for k in ('source','elf_sha256','solver_sha256','native_loop_queries_unsat','symbolic_consumer_paths','symbolic_chunk_updates','retry_states'):
        if sampling['native_provider'][k]!=linux[k]:raise ValueError('different native reader '+k)
    if PKT.sha(v)!=sampling['verus_sha256'] or PKT.sha(v.parent/'z3')!=sampling['solver_sha256']:
        raise ValueError('different uniform reader tools')
    return p,origin,linux

def stage(w,p):
    entry,_=issuer.stage(w,p)
    kernel=ROOT/'tee/boundary/src/challenge_sampling.rs'
    entry.with_name('challenge_sampling.rs').write_bytes(kernel.read_bytes()+b'\n'+KERNEL.read_bytes())
    shutil.copyfile(NATIVE/'sampling.rs',entry.with_name('client_sampling.rs'))
    shutil.copyfile(ARTICLE,entry.with_name(ARTICLE.name))
    with entry.open('a') as f:
        f.write('\npub use confined_boundary::noise_encoding;\n#[path="challenge_sampling.rs"] pub mod challenge_sampling;\n#[path="client_sampling.rs"] pub mod client_draw_sampling;\ninclude!("client_challenge_exposure.rs");\n')
    return entry

def flags(w,v):
    a=issuer.flags(w,v);a[a.index('--crate-name')+1]='client_challenge_exposure'
    return a

def unique(src,old,new):
    if src.count(old)!=1:raise ValueError('changed source fixture anchor '+old[:80])
    return src.replace(old,new)

def constructor():
    s=CHANNEL.read_text()
    decl=s.index('pub struct ClientStart {');stop=s.index('    pub fn challenge(&self)',decl)
    fn=s.index('    pub fn into_effect_parts(self)',stop)
    code=s[decl:stop]+s[fn:s.index('\n',fn)]+'\n}\n'
    compact=''.join(code.split())
    for expected in ('letmutnonce=[0;32];','resolver.resolve_rng().ok_or(Error::Crypto)?.try_fill_bytes(&mutnonce)?;',
                     'Ok(Self{nonce,resolver})','(self.nonce,self.resolver)'):
        if compact.count(expected)!=1:raise ValueError('changed source nonce transport')
    proto=''.join(PROTOCOL.read_text().split())
    for expected in ('let(nonce,resolver)=ClientStart::new(resolver).map_err(failed)?.into_effect_parts();',
                     'connect_with(stream,policy,nonce,primitives)','effects::connect(&mutChecked::new(StreamIo(stream)),&mutprimitives,expected,&nonce,&mutoffer)'):
        if expected not in proto:raise ValueError('changed Nitro client connection')
    return code

def run_fixture(w,v):
    samples=w/'challenge-documents';samples.mkdir();PKT.capture(['python3',issuer.FIXTURE,samples],w)
    code=constructor();(w/'client_constructor.rs').write_text(code);shutil.copyfile(FIXTURE,w/FIXTURE.name)
    # Keep the original offline credentials, sealed port, real verifier and acceptance cases.
    src=issuer.VECTORS.read_text()
    src=unique(src,'    for name in ["prior enrollment",','''    sampler::errors();
    let mut cursor=draw::Cursor::new();
    let pending=cursor.begin(&ledger);
    let mut held=Some(draw::full_read(sampler::read([3;32]),pending));
    for name in ["prior enrollment",''')
    first='let r=origin::check(&mut issuer,&mut book,&mut d,&mut q,&mut p,&mut j,&[3;32],mode,policy,257,4098,\n            &received,&mut attested,&mut first,&mut ledger,&authority());'
    src=unique(src,first,'''let r=if name=="prior enrollment" || name=="current" || name=="equivalent reissue" {
            origin::check(&mut issuer,&mut book,&mut d,&mut q,&mut p,&mut j,&[3;32],mode,policy,257,4098,
                &received,&mut attested,&mut first,&mut ledger,&authority())
        }else{
            let started=if name=="prior on repeated challenge"{held.take().unwrap()}else{
                let pending=cursor.begin(&ledger);draw::full_read(sampler::read([3;32]),pending)};
            draw::use_draw(started,&mut issuer,&mut book,&mut d,&mut q,&mut p,&mut j,mode,policy,257,4098,
                &received,&mut attested,&mut first,&mut ledger,&authority()).0
        };''')
    head='extern crate client_challenge_exposure as issuer_offer_origin;\nuse issuer_offer_origin::client_challenge_exposure as draw;\n#[path="client_challenge_fixture.rs"] mod sampler;\n'
    f=w/'client_challenge_vectors.rs';f.write_text(head+src)
    with tempfile.TemporaryDirectory(prefix='client-challenge-exe-',dir=os.getenv('ZDR_EXEC_TMP','/tmp')) as tmp:
        exe=Path(tmp)/'check'
        PKT.capture(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols','-L',f'dependency={w}',
            '-L',f'dependency={v.parent}','--extern',f'client_challenge_exposure={w}/libclient_challenge_exposure.rlib',
            '--extern',f'confined_boundary={w}/libconfined_boundary.rlib','--extern',f'query_driver={w}/libquery_driver.rlib',
            '--extern',f'vstd={v.parent}/libvstd.rlib',f,'-o',exe],w)
        _,out=PKT.capture([exe,samples,issuer.FIXTURE],w)
    expected=json.loads(ORIGIN.read_bytes())['executed']
    if out.strip().splitlines()!=expected:raise ValueError('changed public fixture results\n'+out)
    return {'client_start_cases':['one full buffer','unavailable resolver','error after partial buffer'],
            'approvals':expected,'source_fixture_sha256':PKT.sha(f),'constructor_sha256':PKT.sha(w/'client_constructor.rs')}

CONTROLS=(
    ('begin','discard_pre_draw_issuances','before:Ghost(ledger.history()),index:self.used','before:Ghost(Seq::empty()),index:self.used'),
    ('begin','keep_draw_index','self.used=Ghost(self.used@+1)','self.used=Ghost(self.used@)'),
    ('use_draw','approve_under_other_nonce','journal,&s.nonce,mode,expected','journal,&[0u8;32],mode,expected'),
    ('prior','charge_post_draw_owner_as_uniform','else{Cause::AfterDraw}','else{Cause::Exposed}'),
    ('prior','reuse_sampler_ordinal','if !ordered(out,i,d) || !linked(p,s,d,x){Cause::Unlinked}',
        'if !linked(p,s,d,x){Cause::Unlinked}'),
    ('mixture','discard_auxiliary_weight_on_risk','exact:a.exact+w*exact(p,m,h,q)','exact:a.exact+exact(p,m,h,q)'),
    ('partition','count_duplicate_candidates','if hit(p,h,x){fair::power(m,r)}else{exact(p,m,h.push(x),r)}',
        'if hit(p,h,x){2*fair::power(m,r)}else{exact(p,m,h.push(x),r)}'),
    ('partition','skip_nonmatching_continuation','if hit(p,h,x){fair::power(m,r)}else{exact(p,m,h.push(x),r)}',
        'if hit(p,h,x){fair::power(m,r)}else{0nat}'),
    ('split','omit_unlinked_first_approvals','+bucket::<A,N>(p,xs,Cause::Unlinked)+bucket::<A,N>(p,xs,Cause::AfterDraw)',
        '+bucket::<A,N>(p,xs,Cause::AfterDraw)'),
    ('split','omit_public_caller_first_approvals','bucket::<A,N>(p,xs,Cause::Caller)+bucket::<A,N>(p,xs,Cause::Unlinked)',
        'bucket::<A,N>(p,xs,Cause::Unlinked)'),
    ('coverage_budget','ignore_announced_foreign_challenges','ensures capped(p,m,|i:nat|i+limit),','ensures capped(p,m,|i:nat|i),'),
    ('client32','birthday_only_for_all_origins','(q*limit+fair::pairs(q))*fair::power(m,q)\n    }),',
        'fair::pairs(q)*fair::power(m,q)\n    }),'),
)
def controls(w,v,e):
    path=e.with_name(ARTICLE.name);original=path.read_text();out={}
    for fn,name,old,new in CONTROLS:
        path.write_text(unique(original,old,new))
        try:
            rc,log=PKT.capture([*flags(w,v),'--verify-only-module','client_challenge_exposure','--verify-function','*'+fn,e],w,ok=False)
        finally:path.write_text(original)
        what=re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)$',log,re.M)
        if (not rc or not what or ARTICLE.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'error\[E|resource limit|rlimit|timeout|timed out|internal error',log,re.I)):
            raise ValueError('unexpected semantic control '+name+'\n'+log)
        out[name]=what[1]
    return out

def finish(w,v,d,driver):
    p,origin,linux=references(v)
    if d!=origin['strict_addressed_prerequisites'] or driver!=origin['strict_query_driver']:raise ValueError('different strict imports')
    PKT.checked(w/'query_driver.rs',p['staged_driver_sha256'])
    e=stage(w/'challenge-final',p)
    n=PKT.strict([*flags(w,v),'--no-cheating','--compile','--out-dir',w,e],w)
    run=run_fixture(w,v);neg=controls(w,v,e)
    paths=(Path(__file__).resolve(),ARTICLE,KERNEL,FIXTURE,VECTORS,Path(issuer.__file__),issuer.VECTORS,issuer.FIXTURE,CHANNEL,PROTOCOL,
           NATIVE/'sampling.rs',ROOT/'tee/boundary/src/challenge_sampling.rs')
    return {'inputs_sha256':{str(f.relative_to(ROOT)):PKT.sha(f) for f in paths},'parents_sha256':{str(f.relative_to(ROOT)):h for f,h in PINS.items()},
            'tools_sha256':origin['tools_sha256'],'strict_addressed_prerequisites':d,'strict_query_driver':driver,'strict_joined':n,
            'trusted_client_elf_sha256':linux['elf_sha256'],'semantic_controls':neg,'executed':run,'finite_examples':cases()}

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=cli.parse_args()
    if not args.verus:cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='client-challenge-exposure-') as tmp:
        w=Path(tmp);v=args.verus.resolve();references(v)
        result=finish(w,v,issuer.public.joint.dependencies(w,v),issuer.public.driver(w,v))
    print(json.dumps(result,indent=2,sort_keys=True))
