"""Replay the restricted, single-owner header/issued-application participant."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from runtime import exercise
from stage import HERE,stage

PARENTS={
    'proof/native-encoder-access/evidence.json':'93fb75a9e53f41a6e8146fb5082c700e614bdb95921f9948042969c32b1d220d',
    'proof/transparent-issued-service/evidence.json':'aa2e299163954983ccd8f500c0807e94f8b43a250b10f53b4ae94eebc62fd623',
    'proof/stopped-private-receipt-header/evidence.json':'9faba8a20802de0e4d635e6c6cad673567b3d7b8b28d3a58ebedfa228d0fa59d',
    'proof/request-header-source-view/evidence.json':'fbe5402a6265f6ba5ff85c38948200c71a322c1d0702522ab4cc0a3be0c7e0ce',
}
COUNTS=re.compile(r'^verification results:: (\d+) verified, 0 errors$',re.M)
ERROR=re.compile(r'^error: (postcondition not satisfied|assertion failed|precondition not satisfied)',re.M)
MUTATIONS={
    'take_foreign_encoder_edge':('header','begin','if e.owner!=owner{return Began::Wait(grant);}','if false{return Began::Wait(grant);}'),
    'rewind_partial_header':('header','emit','&h.wire[h.done..end]','&h.wire[0..n]'),
    'forward_without_complete_header':('header','forward','h.done!=4 ||','false ||'),
    'waive_actual_ciphertext_read':('bridge','application_posted','if !posted.matches(req)','if false'),
    'release_on_failed_receipt_flush':('private_peer','receive','if effects::write_frame(out,&digest,32).is_err()','if effects::write_frame(out,&digest,32).is_err() && false'),
    'run_despite_stop':('issued_experiment','resume','if stop{return End::Stopped;}','if false{return End::Stopped;}'),
    'lose_early_checkpoint_byte':('issued_experiment','private_vote','Some((88+k) as usize)','Some((87+k) as usize)'),
    'discard_uncovered_ticket':('issued_worlds','coupled','residual:c.residual+if good{0nat}else{w}','residual:c.residual'),
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def command(cmd,work):
    return subprocess.run(list(map(str,cmd)),cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)


def inputs(root,v):
    ps={}
    for path,pin in PARENTS.items():
        if sha(root/path)!=pin:raise ValueError('changed parent '+path)
        ps[path.split('/')[1]]=json.loads((root/path).read_bytes())
    s=ps['transparent-issued-service'];j=ps['stopped-private-receipt-header'];a=ps['native-encoder-access']
    if s['images']!=j['images'] or s['production_tree_sha256']!=j['production_boundary_tree_sha256']:
        raise ValueError('incompatible service/client trees')
    if a['images']!=s['images']:
        raise ValueError('incompatible compiled encoder identity')
    for f in ('decode.rs',):
        path='proof/native-encoder-access/'+f
        if sha(root/path)!=a['inputs_sha256'][path]:raise ValueError('changed access decoder')
    for slug,files in [('request-header-source-view',['cuts.rs']),('stopped-private-receipt-header',['tester.rs','observer.rs']),
                       ('transparent-issued-service',['check.py','port.rs','driver.rs','vectors.rs'])]:
        for f in files:
            path='proof/'+slug+'/'+f
            if sha(root/path)!=ps[slug]['inputs_sha256'][path]:raise ValueError('changed proof input '+path)
    for name,pin in s['tools_sha256'].items():
        if sha(v.parent/name)!=pin:raise ValueError('changed verifier '+name)
    rust=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
    if sha(rust)!=s['rustc_sha256']:raise ValueError('changed compiler')
    return s,j


def controls(cmd,w,entry):
    result={}
    for label,(mod,fn,old,new) in MUTATIONS.items():
        path=entry.with_name(mod+'.rs')
        s=path.read_text()
        if s.count(old)!=1:raise ValueError('changed mutation anchor '+label)
        path.write_text(s.replace(old,new))
        try:
            p=command([*cmd,'--verify-only-module',mod,'--verify-function','*'+fn,entry],w)
        finally:
            path.write_text(s)
        if not p.returncode or not ERROR.search(p.stdout) or re.search(r'error\[E|resource limit|timed out|internal error',p.stdout,re.I):
            raise ValueError(label+' did not fail semantically\n'+p.stdout[-3800:])
        result[label]=mod+'::'+fn
        print('rejected '+label,file=sys.stderr,flush=True)
    return result


def visibility(w,v):
    # An ordinary public caller cannot acquire keys or turn the seal-ready
    # capability into a private awaiting endpoint. These failures are Rust type/privacy errors.
    samples={
        'ready_private_packet':'fn take(x:b::private_peer::SealReady){let _=x.packet;}',
        'awaiting_private_transport':'fn take<P:b::noise_nk::Primitives>(x:b::private_peer::PrivateWait<P>){let _=x.endpoint;}',
        'ready_consumed_once':'fn take<I:b::effects::Io>(x:b::private_peer::SealReady,e:&b::header::Edge,i:&I){let _=b::header::begin(x,e,i);let _=b::header::begin(x,e,i);}',
    }
    results={}
    for name,sample in samples.items():
        path=w/'visibility.rs'
        path.write_text('extern crate confined_boundary as b;\n'+sample+'\n')
        p=command(['rustc','--crate-type','lib','--edition','2021','-L','dependency='+str(w),'-L','dependency='+str(v.parent),
                   '--extern','confined_boundary='+str(w/'libconfined_boundary.rlib'),path],w)
        code='E0382' if name=='ready_consumed_once' else 'E0616'
        if not p.returncode or 'error['+code+']' not in p.stdout or 'unresolved' in p.stdout:
            raise ValueError('unexpected role check '+name+'\n'+p.stdout[-2500:])
        results[name]=code
    return results


def finish(root,w,entry,v,parents):
    base=[v,'--crate-name','confined_boundary','--crate-type','lib','--num-threads','1','--triggers-mode','silent','--rlimit','55']
    p=command([*base,'--no-cheating','--compile',entry],w)
    verified=COUNTS.search(p.stdout)
    if p.returncode or not verified or 'partial verification' in p.stdout:raise ValueError(p.stdout[-4900:])
    print(verified.group(),file=sys.stderr,flush=True)
    vectors=exercise(root,w/'fixture',w/'libconfined_boundary.rlib',v)
    print(vectors['summary'],file=sys.stderr,flush=True)
    roles=visibility(w,v)
    rejects=controls(base,w,entry)
    return report(root,entry,parents,int(verified[1]),vectors,rejects,roles)


def report(root,entry,parents,verified,vectors,rejects,roles):
    s,j=parents
    files={p.name:sha(p) for p in sorted(entry.parent.glob('*.rs'))}
    relevant=['tee/src/noise.rs','tee/src/memory.rs','tee/Cargo.lock','tee/vendor/snow/Cargo.toml','assurance/security-experiment.md',
              'proof/fresh-issuer-responder/vectors.rs','proof/generated-responder-commit/samples.py',
              'proof/native-encoder-access/decode.rs','proof/transparent-issued-service/port.rs',
              'proof/stopped-private-receipt-header/observer.rs','proof/stopped-private-receipt-header/tester.rs',
              'proof/request-header-source-view/cuts.rs']
    return {
        'schema':'causal-issued-application/v1','source_revision':'cbe043e1a19e9527e973cfbf7290fd6372bd0ce2',
        'parents_sha256':PARENTS,'images':s['images'],'production_tree_sha256':s['production_tree_sha256'],
        'receipt_game_sha256':j['game_sha256'],'receipt_query_expression_sha256':j['receipt_query_expression_sha256'],
        'tools_sha256':s['tools_sha256'],'rustc_sha256':s['rustc_sha256'],'strict_no_cheating':verified,
        'staged_sha256':files,'semantic_controls':rejects,'ordinary':vectors,'role_controls':roles,
        'inputs_sha256':{**{f'proof/causal-issued-application/{p.name}':sha(p) for p in sorted(HERE.iterdir())
                              if p.suffix in {'.py','.rs','.md'}},**{p:sha(root/p) for p in relevant}},
        'scope':{'scope':'one post-handshake addressed application exchange',
                 'header_api':'only an owner seal-ready grant and previously attributed encoder accesses',
                 'header_stop':'after returned quota 0..4 before public ciphertext supplied',
                 'forwarding':'same public posted request compared before original protected handler',
                 'client_delivery':'original successful private response open followed by complete digest-frame flush',
                 'handler_calls_on_completion':1,'public_client_bytes_after_prelude':'encoded body length + 65',
                 'response_bytes':'4 + genuine response ciphertext length','client_receipt_hashes_on_completion':1,
                 'selected_field_equality':'two directional reached open/seal identities and reciprocal first-use keys',
                 'coupled_projection':'early client cut, client stream, server response frame, private recipient and complete record',
                 'residual':'arbitrary other observations or missing alignment charged once per paired ticket',
                 'extra_resources':['authorized protected client submission','retained legitimate service','owner-matched timely exact Access','paired finite-law realization'],
                 'private_value_exposed_to_public_participant':False,'client_flush_failure_implies_no_private_delivery':True,
                 'v1_demand_timing_match':None,'default_ideal_live_responder':None,'deployment_probability':None,'v1_epsilon':None},
    }


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=HERE.parents[1]);p.add_argument('--verus',default=os.environ.get('ZDR_VERUS','verus'))
    p.add_argument('--write',action='store_true');a=p.parse_args()
    v=Path(shutil.which(a.verus) or a.verus).resolve();root=a.root.resolve()
    parents=inputs(root,v)
    with tempfile.TemporaryDirectory(prefix='zdr-causal-issued-') as scratch:
        w=Path(scratch);entry=stage(root,w,v);result=finish(root,w,entry,v,parents)
    path=HERE/'evidence.json'
    if a.write:path.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    elif result!=json.loads(path.read_bytes()):raise ValueError('changed causal participant receipt')
    print(json.dumps({'positive':result['strict_no_cheating'],'rejected':len(result['semantic_controls']),'ordinary':result['ordinary']},sort_keys=True))


if __name__=='__main__':main()
