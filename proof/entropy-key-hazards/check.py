"""Bind both release artifacts and check first entropy/key charges and public projections."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from stage import HERE, QUOTIENT, stage
from vectors import examples

LEAF='proof/entropy-key-hazards/'
FALL='proof/client-ctr-device-fallback/evidence.json'
CLIENT='proof/client-entropy/evidence.json'
SERVICE='proof/public-key-sampling/native-alias-vectors.json'
COUNT='proof/public-key-sampling/collision-count-evidence.json'
MODEL='proof/causal-issued-application/evidence.json'
PARENTS={
    FALL:'5f2e728a0c10797964ce39913b5f990d04884d17c209b1ae1440c6eab1d2a67a',
    CLIENT:'e3593e3fa10aee975499a1a9bdc4ffcb2f8f6327f9c391ddda9acc17a6ec0ce2',
    SERVICE:'f16898a1c8a6f76e01e2a89815286fd96a23c6ff8fb654878310efb4921a4d0f',
    COUNT:'0032fd8a22e56f3c3c7831629705139673e716ecd0afd3cf593f827aebd0d2cb',
    MODEL:'b2c37a4a170fe15cf1b5a3e447f6532cc3d3c42b81d22cc797e7391622f43234',
}
MUTATIONS={
    'discard reflected class':('aliases','membership','if x<=offset() { b.push((offset()-x) as nat) } else { b }','b'),
    'omit second preimage':('public_price','public_price','if x<=offset(){2}else{1}','1'),
    'call refusal recovered':('accounting','selected_pool','if s.bytes.len()<48 {Seed::Refused}','if s.bytes.len()<48 {Seed::Recovered}'),
    'charge later disagreement':('accounting','common','Some(c)=>Some(c),None=>step(es.last(),prior(p),project,excluded)',
        'Some(_)=>None,None=>step(es.last(),prior(p),project,excluded)'),
    'drop first-repeated generation':('frontier','scan','cs.push(Candidate{history:h,index:left,weight:w})','cs'),
    'ignore public return bytes':('observation','original_bytes','Visible::Key(pk(if left_arm{left}else{right}))','Visible::Key(Seq::empty())'),
    'omit conditional concentration':('aliases','conditional_price','+excess(xs,blocked(prior)),','+0,'),
}


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok,message):
    if not ok: raise ValueError(message)


def linked(image,layout):
    binary=image.read_bytes()
    ph=struct.unpack_from('<Q',binary,32)[0]
    step,num=struct.unpack_from('<HH',binary,54)
    segments=[struct.unpack_from('<IIQQQQQQ',binary,ph+k*step) for k in range(num)]
    ranges={}
    for name,s in layout.items():
        a=int(s['pc'],16); n=s['bytes']
        matching=[off+a-v for kind,flags,off,v,_,size,_,_ in segments if kind==1 and flags&1 and v<=a<=v+size-n]
        require(len(matching)==1,'different executable mapping '+name)
        off=matching[0]
        require(hashlib.sha256(binary[off:off+n]).hexdigest()==s['sha256'],'different linked function '+name)
        ranges[name]={k:s[k] for k in ('pc','bytes','sha256')}
    return ranges


def verify(root,w,a):
    stage(root,w)
    cmd=[a.verus,'--num-threads','1','--crate-type','lib','--triggers-mode','silent','--out-dir',w]
    def test(args):
        r=subprocess.run([*cmd,*args,w/'lib.rs'],cwd=w,text=True,capture_output=True,timeout=180)
        return r.returncode,r.stdout+r.stderr
    rc,log=test(['--no-cheating'])
    counts=re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
    require(not rc and counts and 'partial verification' not in log,log[-4000:])
    rejected={}
    for label,(mod,fn,old,new) in MUTATIONS.items():
        p=w/(mod+'.rs');s=p.read_text()
        require(s.count(old)==1,'changed mutation '+label)
        p.write_text(s.replace(old,new))
        try:
            rc,log=test(['--verify-only-module',mod,'--verify-function',fn])
        finally:
            p.write_text(s)
        require(rc and re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)',log,re.M)
                and not re.search(r'error\[E|resource limit|time.?out|internal error',log,re.I),
                'missing semantic rejection '+label+'\n'+log[-1500:])
        rejected[label]=mod+'::'+fn
    return int(counts[1]),rejected,{f.name:sha(f) for f in sorted(w.glob('*.rs'))}


def check(root,w,a):
    docs={}
    for p,digest in PARENTS.items():
        require(sha(root/p)==digest,'different parent '+p);docs[p]=json.loads((root/p).read_bytes())
    images=docs[MODEL]['images']
    require(sha(a.client)==images['client']==docs[FALL]['client_sha256']==docs[CLIENT]['elf_sha256'],'different trusted client')
    require(sha(a.original)==images['original'] and sha(a.framed)==images['framed'],'different selected services')
    fall=docs[FALL]
    require(fall['result']['total_data_returns_max']==156 and fall['scope']['deployment_fallback_frequency'] is None,'changed native admission')
    tools={'verus':a.verus,'z3':a.verus.parent/'z3','rust_verify':a.verus.parent/'rust_verify','vstd.vir':a.verus.parent/'vstd.vir'}
    for n,p in tools.items():
        require(sha(p)==fall['tools_sha256'][n],'changed strict verifier '+n)
    paths=(QUOTIENT,'proof/client-entropy/layout.json','experiments/static-sha256/client-edwards-layout.json',
           'experiments/static-sha256/edwards-layout.json','experiments/static-sha256/native-boundary-layout.json',
           'experiments/static-sha256/edwards_provider_collisions.ml')
    inputs={p:sha(root/p) for p in paths}
    for p,digest in fall['inputs_sha256'].items():
        # Reuse the frozen publication runner, independently of later documentation edits.
        if p.endswith('.py'):
            require(sha(root/p)==digest,'changed source publication runner '+p)
    for n,d in docs[SERVICE]['inputs'].items():
        if n==paths[3]:
            # Three later data annotations extended this manifest. Recover the
            # exact byte serialization used in the earlier two-image replay.
            historical=json.loads((root/n).read_bytes())
            for symbol in historical.values():
                for added in ('identity_vectors','identity_vector','twice_edwards_d'):
                    symbol.pop(added,None)
            prior_bytes=(json.dumps(historical,indent=2)+'\n').encode()
            require(hashlib.sha256(prior_bytes).hexdigest()==d,'different original fixed-base layout')
        else:
            require(sha(root/n)==d,'changed linked QEMU fixture '+n)
    require(sha(a.qemu)==docs[SERVICE]['qemu_sha256'],'different public fixed-base runner')
    require('RFC7748_FIXED_BASE_BYTE_CLASSIFICATION' in docs[COUNT]['new_exports'],'missing standard classification')
    layout=lambda p:json.loads((root/p).read_bytes())
    client_ranges=linked(a.client,{**fall['linked'],**layout(paths[1]),**layout(paths[2])})
    service_layout={**layout(paths[3]),'snow_set':layout(paths[4])['snow_set']}
    service_ranges=linked(a.original,service_layout)
    require(linked(a.framed,service_layout)==service_ranges,'different service arithmetic')
    sys.path[:0]=[str(root/'proof'/n) for n in ('client-ctr-device-fallback','client-ctr-primary-source','client-ctr-instantiate',
          'client-p384-signature-input','client-p384-field-add','client-cose-signature','nsm-issuer','client-p384','public-key-sampling')]
    import issue
    raw=a.client.read_bytes()
    handoffs=json.loads(json.dumps({name:issue.joined(raw,name) for name in issue.CASES}))
    require(handoffs==fall['joined_handoffs'],'different primary publication or failure')
    import check_fixed_base_vectors as sample
    native={}
    for name in ('original','framed'):
        observed=sample.run(getattr(a,name),a.clang,a.lld,a.qemu)
        require(observed in docs[SERVICE]['images'],'different linked service fixed-base output')
        native[name]=observed
    tests,negative=examples(images,native,fall)
    count,rejected,staged=verify(root,w,a)
    for p in HERE.iterdir():
        if p.suffix in ('.md','.py','.rs'):
            inputs[LEAF+p.name]=sha(p)
    return dict(schema='entropy-key-hazards/v1',source_revision='eed4b4267a0007a36b50205a42988f1b7a04919e',images=images,
        parents_sha256=PARENTS,inputs_sha256=inputs,tools_sha256={n:sha(p) for n,p in tools.items()},
        native_ranges={'client':client_ranges,'common_service':service_ranges},public_setter_runs=native,
        source_publications=handoffs,strict_verus=count,staged_sha256=staged,semantic_controls=rejected,
        public_examples=tests,input_controls=negative,
        scope={'observer':'fixed whole named projection with actual public key bytes, outside support copied',
               'pricing':'disjoint first cause on an addressed paired row, with optional repeated-key exclusion',
               'key_classes':'prior distinct public classes with one or two clamped preimages',
               'prior_observer_and_complete_joint_law_required':True,'physical_entropy':None,'physical_failure_rates':None,
               'universal_native_curve_replayed_here':False,'private_indices_supplied_to_observer':False,
               'fallback_implies_unavailable':False,'new_packet_primitive_bound':False,'production_epsilon':None})


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources',type=Path,default=HERE.parents[1]);parser.add_argument('--write',action='store_true')
    for name in ('client','original','framed','verus','qemu','clang','lld'):
        parser.add_argument('--'+name,type=Path,required=True)
    a=parser.parse_args()
    for k,v in vars(a).items():
        if isinstance(v,Path):setattr(a,k,v.absolute())
    with TemporaryDirectory() as w:
        receipt=check(a.sources,Path(w),a)
    path=HERE/'evidence.json'
    if a.write:path.write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
    else:require(json.loads(path.read_bytes())==receipt,'receipt differs')
    print(f"{receipt['strict_verus']} strict obligations, {len(receipt['semantic_controls'])} semantic controls, "
          f"{len(receipt['input_controls'])} rejected inputs; both sets of public key vectors match")

if __name__=='__main__':
    main()
