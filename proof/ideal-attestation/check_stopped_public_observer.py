#!/usr/bin/env python3
"""Verify the stopping monitor and its finite-law transfer, and replay frozen public relay streams."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import stopped_public_observer_fixtures as fixture

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
JOINT = HERE / 'joint_environment_evidence.json'
MONITOR = HERE / 'stopped_public_observer.rs'
LAW = HERE / 'stopped_public_observer_law.rs'
VECTORS = HERE / 'stopped_public_observer_vectors.rs'
FIXTURE = HERE / 'stopped_public_observer_fixtures.py'
PARENTS = {
    JOINT: 'e3d2f927009d18b7c79a14045dc516ec3ce16e904fab1a254cbb46deee237729',
    ROOT/'proof/noise-packets/native_relay_evidence.json': 'be4e9d2a698f3084796270c470656878c90af20efe621507c6754c73caf74eee',
}
ARCHIVE = {
    HERE/'native_relay_stopping.py': '4e6aa2391e1600dc7cb0a0fb653e835fa7b8087ee8a1aefecb25fe36f45b4712',
    HERE/'setup_population_certificate_data.py': 'fedc14c5e2a38cbf0ac51859a4e7fef41e8d10dc4755e3a64cefceaef2b6ff8b',
    ROOT/'proof/noise-packets/check_native_relay.py': '51e0c7bb9d72696fd7fb2283ad9feb1bb82efb7ab57dd7f32de5a2ea1bd9b700',
    ROOT/'proof/model-decoder/interleaved_peers_evidence.json': 'bd3bcfa58498555e42142486cb7e2497e43fd9e7c13046f4009e5b6bfaeccbe6',
    ROOT/'proof/model-decoder/interleaved_model_answers_evidence.json': '8681cd7165d7f676b5b0b23dc91c13410ae1fc7589c1d33ef8c89ade32b8c5bf',
}
CONTROLS = (
    (MONITOR, 'shape', 'skip_initial_stop', 'by_rule:r(s,Seq::empty())','by_rule:false'),
    (MONITOR, 'prefix', 'resume_after_public_stop','if c.done(){c}else{let h','if c.terminal{c}else{let h'),
    (MONITOR, 'shape', 'invent_terminal','terminal:x.terminal}}','terminal:true}}'),
    (MONITOR, 'observe','ignore_observed_terminal','self.terminal=x.terminal;','self.terminal=false;'),
    (MONITOR, 'decide', 'ignore_destination',' && t.destination==s.destination && starts',' && starts'),
    (MONITOR, 'realized','waive_prefix_realization','requires follows(s,r,base,active),ensures','requires true,ensures'),
    (MONITOR, 'realized','waive_next_event_presence','((i<base.len())==(i<active.len()) && (i<base.len() ==> base[i]==active[i]))','(i<base.len() ==> i<active.len() && base[i]==active[i])'),
    (LAW, 'scaled','erase_seed_weight','((k,row.0),m*row.1)','((k,row.0),row.1)'),
    (LAW, 'selected_test','drop_reverse_guess_bound','&& a<=b+c && b<=a+c','&& a<=b+c'),
    (LAW, 'host_prefix','expose_private_delivery','    expand(t.0,pre)+expand(host_history(t.1),','    (if t.1.len()>0 && t.1[0].private.len()>0 {Seq::empty()} else {expand(t.0,pre)})+expand(host_history(t.1),'),
    (LAW, 'active','waive_reference_realization','        forall|i:int|0<=i<rs.len() && (#[trigger]rs[i]).1>0 ==> follows(kr(rs[i].0),rule,rb(rs[i].0),ra(rs[i].0)),','        true,'),
    (LAW, 'independent','unscaled_loss_with_weighted_seed','ensures ({let a=product(keys,l);let b=product(keys,r);let d=weight(keys)*w;let cost=weight(keys)*c;', 'ensures ({let a=product(keys,l);let b=product(keys,r);let d=weight(keys)*w;let cost=c;'),
)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pinned(path, digest):
    if sha(path) != digest:
        raise ValueError('changed input ' + str(path))


def stage(work):
    for path,digest in {**PARENTS, **ARCHIVE}.items():
        pinned(path,digest)
    info=json.loads(JOINT.read_bytes())
    for name,digest in info['inputs_sha256'].items():
        pinned(ROOT/name,digest)
    sources=[HERE/'joint_environment.rs', HERE/'joint_routing.rs',
             ROOT/'tee/boundary/src/finite_oracle.rs', MONITOR, LAW]
    for path in sources:
        copied=work/path.relative_to(ROOT)
        copied.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(path,copied)
    entry=(work/MONITOR.relative_to(ROOT)).with_name('lib.rs')
    entry.write_text('\n'.join('include!("'+f.name+'");' for f in (HERE/'joint_environment.rs',MONITOR,LAW))+'\n')
    return entry


def verify(work, verus, entry, target=None):
    args=[verus,'--num-threads','1','--triggers-mode','silent','--rlimit','60','--crate-type','lib',
          '--crate-name','stop','--out-dir',work]
    if target:
        args.extend(['--verify-only-module',target[0],'--verify-function','*'+target[1]])
    else:
        args.extend(['--no-cheating','--compile'])
    return subprocess.run([*args,entry],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)


def controls(work,verus,entry):
    out={}
    for article,fn,name,old,new in CONTROLS:
        path=entry.with_name(article.name)
        source=path.read_text()
        if source.count(old)!=1:
            raise ValueError('changed control '+name)
        path.write_text(source.replace(old,new))
        module='stopped_public_observer' if article==MONITOR else 'stopped_public_law'
        try:
            result=verify(work,verus,entry,(module,fn))
        finally:
            path.write_text(source)
        log=result.stdout
        diag=re.search(r'^error: (assertion failed|(?:postcondition|precondition|requires) not satisfied|invariant not satisfied at end of loop body)$',log,re.M)
        if (result.returncode==0 or not diag or article.name+':' not in log or
            not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or
            re.search(r'error\[E|resource limit|rlimit|timed out|timeout|internal error',log,re.I)):
            raise ValueError('expected semantic rejection '+name+'\n'+log)
        out[name]={'theorem':module+'::'+fn,'diagnostic':diag[1]}
    return out


def vectors(work,verus):
    with tempfile.TemporaryDirectory(prefix='stop-observer-',dir='/tmp') as exe_dir:
        exe=Path(exe_dir)/'monitor'
        subprocess.run(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols','-L','dependency='+str(work),
                        '-L','dependency='+str(verus.parent),'--extern','stop='+str(work/'libstop.rlib'),
                        '--extern','vstd='+str(verus.parent/'libvstd.rlib'),VECTORS,'-o',exe],cwd=ROOT,check=True)
        return fixture.examples(exe)


def check(work,verus):
    entry=stage(work)
    tools=json.loads(JOINT.read_bytes())['tools_sha256']
    for name,digest in tools.items():
        pinned(verus.parent/name,digest)
    run=verify(work,verus,entry)
    n=re.search(r'^verification results:: (\d+) verified, 0 errors$',run.stdout,re.M)
    if run.returncode or not n or int(n[1])<=34:
        raise ValueError(run.stdout)
    results=vectors(work,verus)
    negative=controls(work,verus,entry)
    paths=[Path(__file__).resolve(),MONITOR,LAW,VECTORS,FIXTURE,HERE/'stopped_public_observer.md',*ARCHIVE,
           HERE/'joint_environment.rs',HERE/'joint_routing.rs',ROOT/'tee/boundary/src/finite_oracle.rs']
    return {'schema':1,'strict_joint_law_and_observer':int(n[1]),'semantic_mutations':negative,
            'archived_and_synthetic_vectors':results,'tools_sha256':tools,
            'parents_sha256':{str(p.relative_to(ROOT)):v for p,v in PARENTS.items()},
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in paths},
            'staged_sources_sha256':{str(p.relative_to(work)):sha(p) for p in sorted(work.rglob('*.rs'))}}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=cli.parse_args()
    if not args.verus:
        cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='stopped-public-observer-') as temp:
        result=check(Path(temp),args.verus.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
