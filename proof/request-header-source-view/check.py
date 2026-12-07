#!/usr/bin/env python3
"""Replay the returned-call proof, joint ideal release bound and ordinary writer vectors."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from stage import once, stage

HERE = Path(__file__).resolve().parent
PARENT = 'proof/causal-ideal-submission/evidence.json'
PARENT_SHA = 'ce64af7d63ca82545168e839aeb68dadbc2b6752d8dad9812dee5480ed691a09'

COUNT = re.compile(r'^verification results:: (\d+) verified, 0 errors',re.M)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def command(args, work):
    return subprocess.run(list(map(str,args)),cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)


def positive(args,work):
    result = command(args,work)
    passed = COUNT.search(result.stdout)
    if result.returncode or not passed:
        raise ValueError(result.stdout[-5200:])
    return int(passed[1])


def flags(verus):
    return [verus,'--num-threads','1','--triggers-mode','silent','--no-cheating','--rlimit','60','--crate-type','lib']


def dependencies(root, work,verus):
    base = flags(verus)
    paths = [('confined_boundary','boundary',root/'tee/boundary/src/lib.rs'),
             ('joint_environment','joint',root/'proof/ideal-attestation/joint_environment.rs')]
    checks = {}
    for crate, stem, entry in paths:
        checks[crate] = positive([*base,'--crate-name',crate,'--compile','--export',f'{stem}.vir',entry],work)
    return checks


def source_order(root):
    markers = {
        'tee/nitro/src/bin/client.rs': ('let mut stream = TcpStream::connect(', 'let session = protocol::connect_nitro(',
            'let input = read_prompt(', 'protocol::encode_request(', 'protocol::request(&mut stream, session, &body)'),
        'tee/nitro/src/protocol.rs': ('let (maximum_request,maximum_response)=session.limits();','if body.len()>maximum_request',
            'SecretBuffer::new(body.len()+9)', 'vec![0;body.len()+25]','effects::request::<_,_,ReceiptHash>'),
        'tee/boundary/src/client.rs': ('let n=match composition::send_request(&mut self.state,id,body,record,ciphertext,self.max_request as usize)',),
        'tee/boundary/src/effects.rs': ('let result=write_frame(io,bytes,maximum);','let (awaiting,n)=match session.request(','let emitted=emit::<I,T>(io,&encrypted[..n]',
            'let n=match read_frame(io,incoming','let code=match awaiting.finish('),
        'tee/nitro/src/bin/relay.rs': ('let mut tcp_read = tcp.try_clone()', 'io::copy(&mut tcp_read, &mut vsock_write)',
            'io::copy(&mut vsock, &mut tcp)'),
    }
    for key, names in markers.items():
        text = (root/key).read_text()
        if any(text.count(x)!=1 for x in names):
            raise ValueError(f'changed first request path in {key}')
        positions = [text.index(x) for x in names]
        if positions != sorted(positions):
            raise ValueError(f'changed first request order in {key}')
    io=(root/'tee/nitro/src/protocol.rs').read_text()
    if io.count('fn write_once(&mut self,bytes:&[u8])->Step { io_step(self.0.write(bytes)) }')!=1:
        raise ValueError('changed single-call stream bridge')
    config = (root/'tee/nitro/src/config.rs').read_text()
    if 'MAX_INPUT: usize = 16 * 1024;' not in config or 'max_request_bytes: (MAX_INPUT + 8) as u32,' not in config:
        raise ValueError('changed selected input limit')
    return list(markers)


def local_flags(verus,work):
    args=[*flags(verus),'--crate-name','header_view','-L',f'dependency={work}']
    for name,stem in [('confined_boundary','boundary'),('joint_environment','joint')]:
        args.extend(['--import',f'{name}={work}/{stem}.vir','--extern',f'{name}={work}/lib{name}.rlib'])
    return args


def code(root, work):
    stage(root,work)
    for name in ['article.rs','cuts.rs','law.rs','menu.rs','request.rs']:
        shutil.copyfile(HERE/name,work/name)


def controls(work,args):
    tests = {
        'send full bytes again after short write':('writer','retry','stream.write_once(&bytes[offset..])','stream.write_once(bytes)'),
        'skip header on an admitted frame':('writer','framed_write','if bytes.len()==0 || bytes.len()>maximum','if true || bytes.len()>maximum'),
        'count full payload at first header issue':('writer','framed_write','as int].demand==4','as int].demand==bytes.len()'),
        'misclassify zero-progress boundary':('writer','retry','if n == 0 { return false; }','if n == 0 { return true; }'),
        'claim fourth byte from high-byte bucket':('cuts','forced','(lo+25)/256==(hi+25)/256 {3usize}', '(lo+25)/256==(hi+25)/256 {4usize}'),
        'ignore earlier public history':('menu','actual',
            'forall|x:u8,y:u8| x<32 ==> #[trigger] joint::host_history(past(x,y))==joint::host_history(past(0,0)),','true,'),
        'remove a legitimate release class':('menu','actual','hits(32,k,replies)<=releases.len()*cap(k)',
            'hits(32,k,replies)<releases.len()*cap(k)'),
        'credit an unanswered cut':('cuts','fibers','g==Some(header(third(x,y)).take(k))','g.is_none() || g==Some(header(third(x,y)).take(k))'),
        'treat one tag byte as a body byte':('request','send','let n=body.len()+25;','let n=body.len()+24;'),
    }
    focused=[arg for arg in args if arg!='--no-cheating']+['--multiple-errors','0']
    results={}
    for label,(module,fn,before,after) in tests.items():
        path=work/f'{module}.rs'
        original=path.read_text()
        path.write_text(once(original,before,after))
        try:
            out=command([*focused,'--verify-only-module',module,'--verify-function',fn,'article.rs'],work)
        finally:
            path.write_text(original)
        bad = re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied)',out.stdout,re.M)
        if (not out.returncode or not bad or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',out.stdout)
                or re.search(r'resource limit|timed? ?out|error\[E[0-9]+\]',out.stdout,re.I)):
            raise ValueError(label+'\n'+out.stdout[-3600:])
        results[label]=bad[1]
    return results


def vectors(root,work):
    # Compile through ordinary Cargo so Verus ghosts are fully erased in the
    # external Raw trait too. No oracle stubs are supplied to the fixture.
    manifest = f'''[package]
name="header-view"
version="0.1.0"
edition="2021"
[lints.rust]
unexpected_cfgs = {{ level = "warn", check-cfg = ['cfg(verus_keep_ghost)','cfg(verus_keep_ghost_body)'] }}
[lib]
path="article.rs"
[[bin]]
name="vectors"
path={json.dumps(str(HERE/'vectors.rs'))}
[dependencies]
confined-boundary={{path={json.dumps(str(root/'tee/boundary'))}}}
vstd={{path={json.dumps(str(root/'.tools/verus-source/source/vstd'))},default-features=false}}
'''
    (work/'Cargo.toml').write_text(manifest)
    shutil.copyfile(root/'tee/Cargo.lock',work/'Cargo.lock')
    build=command(['cargo','build','--jobs','1','--release','--offline','--bin','vectors'],work)
    if build.returncode:
        raise ValueError(build.stdout[-4000:])
    import tomllib
    def registry(path):
        return {(p['name'],p['version'],p['source'],p['checksum'])
                for p in tomllib.loads(path.read_text())['package'] if 'source' in p}
    if not registry(work/'Cargo.lock') <= registry(root/'tee/Cargo.lock'):
        raise ValueError('unexpected registry dependency')
    run=command([work/'target/release/vectors'],work)
    msg='99 production/recorded writer pairs; 1228660 public range/cut checks'
    if run.returncode or run.stdout.strip()!=msg:
        raise ValueError(run.stdout[-2000:])
    # Independent count over every privately chosen test request at every cut.
    words=[(256+256*x+y).to_bytes(4,'big') for x in range(32) for y in range(256)]
    maxima=[max(Counter(w[:k] for w in words).values()) for k in range(5)]
    if maxima!=[8192,8192,8192,256,1]:
        raise ValueError(maxima)
    # Let the prior release name the parity of the high-byte index. Assign
    # a third-byte guess separately in each stratum. Both guesses are reached.
    released=[(w[2]-1)%2 for w in words]
    best=sum(max(Counter(w[:3] for w,l in zip(words,released) if l==r).values()) for r in (0,1))
    if best!=512:
        raise ValueError(best)
    return {'original_and_specialized_writer_pairs':99,'range_and_cut_checks':1228660,
            'private_choices':8192,'single_release_best_hits_by_cut':maxima,'two_release_exact_third_byte_hits':best}


def finish(root,work,verus,dep_counts,write):
    parent=json.loads((root/PARENT).read_bytes())
    if sha(root/PARENT)!=PARENT_SHA:
        raise ValueError('changed ideal submission parent')
    pins={name:sha(verus.parent/name) for name in parent['tools_sha256']}
    if pins!=parent['tools_sha256']:
        raise ValueError('changed verifier')
    cpath=Path(subprocess.check_output(['rustc','--print','sysroot'],text=True).strip())/'bin/rustc'
    if sha(cpath)!=parent['rustc_sha256']:
        raise ValueError('changed compiler')
    source=source_order(root)
    code(root,work)
    args=local_flags(verus,work)
    verified=positive([*args,'--compile','--export','header_view.vir','article.rs'],work)
    rejected=controls(work,args)
    runtime=vectors(root,work)
    inputs={'proof/request-header-source-view/'+p.name:sha(p) for p in HERE.iterdir()
            if p.suffix in ('.py','.rs') or p.name=='README.md'}
    for key in set(source)|{'assurance/security-experiment.md','tee/boundary/src/stream.rs','tee/boundary/src/offer.rs',
            'tee/boundary/src/composition.rs','tee/boundary/src/records.rs','tee/boundary/Cargo.toml','tee/Cargo.lock',
            'tee/nitro/src/config.rs','proof/ideal-attestation/joint_environment.rs'}:
        inputs[key]=sha(root/key)
    index={p.relative_to(root).as_posix():sha(p) for p in sorted((root/'tee/boundary/src').rglob('*.rs'))}
    original=hashlib.sha256(json.dumps(index,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    if original!=parent['production_boundary_tree_sha256']:
        raise ValueError('changed tested boundary')
    data={'schema':'request-header-source-view/v1','source_revision':'279fc3e1f5bbef11b948aebfa6fb34c3a780a3e8','parents_sha256':{PARENT:PARENT_SHA},
          'production_boundary_tree_sha256':original,'tools_sha256':pins,'rustc_sha256':sha(cpath),'inputs_sha256':inputs,
          'staged_writer_sha256':sha(work/'writer.rs'),'strict_verus':{**dep_counts,'header_view':verified},
          'semantic_controls':rejected,'vectors':runtime,
          'scope':{'after':'authenticated client Connect; original request seal succeeds',
                   'selected_max_encoded_request':16392,'first_logical_demand':4,'body_demand_requires_four_header_bytes':True,'returned_eligible_frame_has_first_demand':True,
                   'recorded_raw_transfer_returns_only':True,'nonreturn_fabricated':False,
                   'observed_header_cuts':[0,1,2,3,4],'private_draw_bits':13,
                   'per_fixed_view_release_bound':'min(8192,M*cap(k))/8192; cap=[8192,8192,8192,256,1]',
                   'private_delivery_assumed_equal':False,'universal_prior_traffic_length_event':None,
                   'trusted_client_allocation_visible_to_relay':None,'native_timing_and_queue_law':None,'v1_epsilon':None}}
    path=HERE/'evidence.json'
    if write:
        path.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    elif data!=json.loads(path.read_bytes()):
        raise ValueError('changed request-header source view evidence')
    print(json.dumps({'verified':data['strict_verus'],'controls':len(rejected),'vectors':runtime},sort_keys=True),flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=HERE.parents[1])
    parser.add_argument('--verus',default=os.environ.get('ZDR_VERUS','verus'))
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    verus=Path(shutil.which(args.verus) or args.verus).resolve()
    with tempfile.TemporaryDirectory() as temp:
        w=Path(temp)
        finish(args.root.resolve(),w,verus,dependencies(args.root.resolve(),w,verus),args.write)

if __name__=='__main__':
    main()
