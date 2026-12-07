"""Replay one stopped private header-and-receipt observer on the two verified source paths."""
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

from examples import examples

HERE = Path(__file__).resolve().parent
LEAF = 'proof/stopped-private-receipt-header'
HEADER = 'proof/request-header-source-view/evidence.json'
FORWARD = 'proof/forwarded-offer-receipt/evidence.json'
PARENTS = {
    HEADER: 'fbe5402a6265f6ba5ff85c38948200c71a322c1d0702522ab4cc0a3be0c7e0ce',
    FORWARD: '9e0d0e41342e6fe3bfa5d2d53665ca678f991b48cf99a4a93846635b2cd326fb',
}
MODULES = ['observer', 'population', 'experiment', 'tester']
POSITIVE = re.compile(r'^verification results:: (\d+) verified, 0 errors', re.M)
NEGATIVE = re.compile(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)', re.M)
MUTATIONS = {
    'retroactive_header': ('observer', 'one_execution',
        'early:latch(bytes(q.public),k)', 'early:latch(directed(end,bytes),k)'),
    'forget_early_release': ('observer', 'ideal_cut',
        'bounded(r,k,releases.len()*menu::cap(k))','bounded(r,k,0)'),
    'short_receipt_credit': ('observer', 'private_exchange',
        'word.len()==153+n', 'word.len()+1>=153+n'),
    'waive_unassociated_completion': ('population', 'covers',
        'None=>true,', 'None=>false,'),
    'waive_later_sender': ('population', 'covers',
        '|| origin::exception(source::row(t),owner,past,ei,fd)',
        '|| (origin::exception(source::row(t),owner,past,ei,fd) && !origin::later(t.log,past.len() as int))'),
    'discard_stopped_denominator': ('population', 'inner_bound',
        'mass:t.mass+8192,', 'mass:t.mass+if (h.at)(i).is_some(){8192nat}else{0nat},'),
    'cap_both_by_intersection_only': ('population', 'conditioned',
        'c.both<=c.residual+c.bank_headers', 'c.both<=c.bank_headers'),
    'waive_deadline_in_observer': ('tester', 'verdict',
        'j<88+k || j>word.len()', 'j>word.len()'),
    'renormalize_real_on_pass': ('experiment', 'real_normalized',
        'total+r.weight*8192', 'total'),
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run(cmd,w):
    return subprocess.run(list(map(str,cmd)),cwd=w,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)


def strict(cmd,w):
    result=run(cmd,w)
    hit=POSITIVE.search(result.stdout)
    if result.returncode or not hit:
        raise ValueError(result.stdout[-5200:])
    print(hit.group(),file=sys.stderr,flush=True)
    return int(hit[1])


def check_inputs(root, v):
    parents={}
    for path,expected in PARENTS.items():
        if digest(root/path)!=expected:
            raise ValueError('changed parent '+path)
        parents[path]=json.loads((root/path).read_bytes())
        for name,sha in parents[path]['inputs_sha256'].items():
            if digest(root/name)!=sha:
                raise ValueError('parent replay source changed '+name)
    a,b=parents[HEADER],parents[FORWARD]
    if a['production_boundary_tree_sha256']!=b['production_tree_sha256'] or a['tools_sha256']!=b['tools_sha256']:
        raise ValueError('incompatible verified source trees or toolchains')
    for name,sha in a['tools_sha256'].items():
        if digest(v.parent/name)!=sha:
            raise ValueError('changed verifier '+name)
    rust=Path(subprocess.check_output(['rustc','--print','sysroot'],text=True).strip())/'bin/rustc'
    if digest(rust)!=a['rustc_sha256']:
        raise ValueError('changed rustc')
    return a,b


def rejected(args,w):
    checked={}
    for name,(module,fn,old,new) in MUTATIONS.items():
        path=w/(module+'.rs')
        s=path.read_text()
        if s.count(old)<1:
            raise ValueError('lost mutation anchor '+name)
        # Some postconditions quote an earlier bound verbatim. Change only the
        # targeted statement in that case, leaving its support lemmas intact.
        if name=='cap_both_by_intersection_only':
            pre,post=s.split('pub proof fn conditioned(',1)
            post=post.replace(old,new,1)
            changed=pre+'pub proof fn conditioned('+post
        else:
            if s.count(old)!=1:
                raise ValueError('ambiguous mutation anchor '+name)
            changed=s.replace(old,new)
        path.write_text(changed)
        try:
            rc=run([*args,'--verify-only-module',module,'--verify-function','*'+fn,'article.rs'],w)
        finally:
            path.write_text(s)
        if not rc.returncode or not NEGATIVE.search(rc.stdout) or re.search(r'error\[E|resource limit|timed out|internal error',rc.stdout,re.I):
            raise ValueError(name+' did not fail semantically\n'+rc.stdout[-5400:])
        checked[name]=module+'::'+fn
        print('rejected '+name,file=sys.stderr,flush=True)
    return checked


def check(root,w,verus):
    a,b=check_inputs(root,verus)
    header_dir=(root/HEADER).parent
    sys.path.insert(0,str(header_dir))
    header=load('parent_header_check',header_dir/'check.py')
    forward=load('parent_forward_check',(root/FORWARD).parent/'check.py')
    entry,_,_=forward.stage(root,w,verus)
    staged={p.name:digest(p) for p in entry.parent.glob('*.rs')}
    if staged!=b['staged_sha256']:
        raise ValueError('changed enriched client stage')
    flags=header.flags(verus)
    counts={'forwarded_client':strict([*flags,'--crate-name','confined_boundary','--compile','--export','boundary.vir',entry],w)}
    counts['joint_environment']=strict([*flags,'--crate-name','joint_environment','--compile','--export','joint.vir',
                                          root/'proof/ideal-attestation/joint_environment.rs'],w)
    header.code(root,w)
    if digest(w/'writer.rs')!=a['staged_writer_sha256']:
        raise ValueError('returned writer changed')
    for module in MODULES:
        shutil.copyfile(HERE/(module+'.rs'),w/(module+'.rs'))
    lib=w/'article.rs'
    lib.write_text(lib.read_text()+''.join('pub mod '+module+';\n' for module in MODULES))
    args=header.local_flags(verus,w)
    args[args.index('header_view')]='stopped_header'
    counts['stopped_private_test']=strict([*args,'--compile',lib],w)
    controls=rejected([s for s in args if s!='--no-cheating'],w)
    compiled=run(['rustc','--edition','2021','-L','dependency='+str(w),'-L','dependency='+str(verus.parent),
                  '--extern','stopped_header='+str(w/'libstopped_header.rlib'),HERE/'vectors.rs','-o',w/'vectors'],w)
    if compiled.returncode:
        raise ValueError(compiled.stdout)
    vec=run([w/'vectors'],w)
    expected='header [8192, 8192, 8192, 256, 1]; joint [4096, 4096, 4096, 128, 1]; incomplete 32768; below 40960'
    if vec.returncode or vec.stdout.strip()!=expected:
        raise ValueError(vec.stdout)
    return {
        'schema':'stopped-private-receipt-header/v1','source_revision':'32d58136dd4e9191ab4f0fb74e848c01323818b4',
        'parents_sha256':PARENTS,'images':b['images'],'production_boundary_tree_sha256':b['production_tree_sha256'],
        'staged_writer_sha256':a['staged_writer_sha256'],'game_sha256':b['shared_bit_game_sha256'],
        'receipt_query_expression_sha256':b['receipt_query_expression_sha256'],'tools_sha256':a['tools_sha256'],
        'rustc_sha256':a['rustc_sha256'],'strict_verus':counts,'semantic_controls':controls,
        'inputs_sha256':{LEAF+'/'+f.name:digest(f) for f in sorted(HERE.iterdir()) if f.suffix in ('.py','.rs','.md')},
        'vectors':{'compiled_observer':expected,**examples()},
        'scope':{'theorem':'experiment::both_worlds','test':'latched directed request header AND private terminal receipt threshold',
                 'header_checkpoint':'a common reached 88-byte prefix, then one named public update',
                 'body_bits':13,'length_family':[231,8422],'header_widths':[0,1,2,3,4],'receipt_base':153,
                 'private_length_or_verdict_sent_as_signal':False,'same_advance_and_continuation':True,
                 'zero_vote_for_stopped_before_draw':True,'uniform_after_each_reached_fork':True,
                 'same_real_reach_or_marginal_required':False,'independence_of_two_test_events_required':False,
                 'origin':'same stopped occurrence and reached terminal 13-field receipt; else charge residual',
                 'bound':'min(reach, reached header capacity, credited exceptional cells outside earlier-key bank + summed 2*m*C)',
                 'reference_owner_and_projection_required':True,'deployment_rates':None,'production_release_range':None,
                 'universal_v1_impossibility':False,'v1_epsilon':None},
    }


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=HERE.parents[1])
    parser.add_argument('--verus',default=os.environ.get('ZDR_VERUS','verus'))
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    v=Path(shutil.which(args.verus) or args.verus).resolve()
    with tempfile.TemporaryDirectory() as raw:
        out=check(args.root.resolve(),Path(raw),v)
    path=HERE/'evidence.json'
    if args.write:
        path.write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    elif out!=json.loads(path.read_bytes()):
        raise ValueError('proof evidence changed')
    print(json.dumps({'strict':out['strict_verus'],'controls':len(out['semantic_controls']),'vectors':out['vectors']},sort_keys=True))


if __name__=='__main__':
    main()
