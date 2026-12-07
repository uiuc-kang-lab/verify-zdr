#!/usr/bin/env python3
"""Verify the exact stopped policy gap on the six earlier native socket streams."""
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
from fixture import ARMS, CASES, article, recover, require

HERE=Path(__file__).resolve().parent
NATIVE='proof/paired-socket-prefix-projection/evidence.json'
BRANCH='proof/branching-prefix-reservation/evidence.json'
PINS={NATIVE:'56314da51856af23fb5728507a51990b5bcaa215743d159c5924b2b3ec4a302e',
      BRANCH:'d93d59828280f2e9a5ed8c4502824a1ab9efabd95a078cd9375fa192b4d97961'}
CONTROLS=(
    ('replace_opposite_denominator','law.rs','paired_policy','sum_zero','(y*total(l)) as int','(y*total(r)) as int'),
    ('authorize_missing_common_prefix','law.rs','paired_policy','shared_cut','requires h.is_prefix_of(w),h.len()<w.len(),','requires h.len()<w.len(),'),
    ('test_prior_operation_at_fork','law.rs','paired_policy','attained','c.seen[k as int]==p.header[k as int]',
     'c.seen[k as int-1]==p.header[k as int]'),
    ('charge_live_gap_after_early_stop','law.rs','paired_policy','attained','if cut(s,rule,h).done(){0int}else{variation(l,r)},',
     'variation(l,r),'),
    ('substitute_a_different_announced_policy','law.rs','paired_policy','announcement',
     'c.seen[0].token==Labeled::<E>::Chosen(0)','c.seen[0].token==Labeled::<E>::Chosen(2)'),
    ('overcredit_unmatched_tickets','law.rs','paired_policy','overlap_certificate','if x<y{x}else{y}','if x>y{x}else{y}'),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bind(path,expected):
    require(sha(path)==expected,'changed input '+str(path))


def run(args,work):
    return subprocess.run(args,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=300)


def negative(entry,flags,file,module,method,name,src,mut):
    p=entry.with_name(file)
    p.write_text(mut)
    try:
        job=run([*flags,'--verify-only-module',module,'--verify-function','*'+method,entry],entry.parent)
    finally:
        p.write_text(src)
    log=job.stdout
    why=re.search(r'^error: (assertion failed|(?:postcondition|precondition) not satisfied)',log,re.M)
    require(job.returncode and why and file+':' in log and
            re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log) and
            not re.search(r'error\[E|timeout|timed out|resource limit|internal error',log,re.I),name+'\n'+log)
    return {'theorem':method,'diagnostic':why[1]}


def evidence(root,branch_dir,verus,work):
    native_path=root/NATIVE
    bind(native_path,PINS[NATIVE]);bind(branch_dir/'evidence.json',PINS[BRANCH])
    native=json.loads(native_path.read_bytes())
    branch=json.loads((branch_dir/'evidence.json').read_bytes())
    for name,h in native['inputs_sha256'].items():
        bind(root/name,h)
    for name,h in branch['inputs_sha256'].items():
        bind(branch_dir/Path(name).name,h)
    require(branch['tools_sha256']==native['tools_sha256'],'toolchains differ')
    for name,h in branch['tools_sha256'].items():
        bind(verus.parent/name,h)
    sys.path.insert(0,str(branch_dir))
    spec=importlib.util.spec_from_file_location('frozen_branching_article',branch_dir/'check.py')
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    parent=mod.parents(root,verus)
    entry=mod.light_stage(root,work,parent)
    bind(entry.with_name('application_prefix.rs'),branch['staged_certificate_sha256'])
    words=recover(native)
    generated=article(words)
    measured=entry.with_name('measured.rs')
    measured.write_text(generated)
    proof=entry.with_name('law.rs')
    shutil.copyfile(HERE/'law.rs',proof)
    with entry.open('a') as f:
        f.write('include!("law.rs");\ninclude!("measured.rs");\n')
    flags=[verus,'--crate-type','lib','--edition','2021','--num-threads','1','--triggers-mode','silent',
           '--rlimit','60','--out-dir',work]
    p=run([*flags,'--no-cheating',entry],entry.parent)
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',p.stdout,re.M)
    require(p.returncode==0 and count and 'partial verification' not in p.stdout,p.stdout)
    tests={}
    for name,file,module,fn,before,after in CONTROLS:
        src=entry.with_name(file).read_text();require(src.count(before)==1,'ambiguous mutation '+name)
        tests[name]=negative(entry,flags,file,module,fn,name,src,src.replace(before,after))
    # This alteration occurs inside one actual CPU's post-fork output. It
    # leaves the three advertised next operations and their public header intact.
    changed={c:dict(g) for c,g in words.items()}
    w=list(changed['cortex-a53']['after_header'])
    op,end=w[20]
    require(op[1]=='read' and len(op[2])==1,'changed post-fork receipt byte')
    w[20]=((op[0],op[1],bytes([op[2][0]^1]),op[3]),end)
    changed['cortex-a53']['after_header']=tuple(w)
    tests['different_measured_later_octet']=negative(entry,flags,'measured.rs','measured_policies','measured',
        'different_measured_later_octet',generated,article(changed))
    sample=examples(words)
    return {'schema':'paired-receipt-policy-law-v1','parents_sha256':PINS,'tools_sha256':branch['tools_sha256'],
            'inputs_sha256':{'proof/paired-receipt-policy-law/'+n:sha(HERE/n) for n in ('README.md','check.py','examples.py','fixture.py','law.rs')},
            'native_client_sha256':native['native_client_sha256'],'runner_sha256':native['runner_sha256'],
            'measured_streams_sha256':{cpu:{k:native['profiles'][cpu][k]['trace_sha256'] for k in CASES} for cpu,_ in ARMS},
            'staged_files_sha256':{str(p.relative_to(work)):sha(p) for p in sorted(work.rglob('*.rs'))},
            'strict_verified':int(count[1]),'semantic_controls':tests,'lab_example':sample,
            'scope':{'observer':'recorded peer tuple and paired EOF','common_socket_operations':16,'first_distinct_operation':17,
                     'verdict':'zero if stopped on common prefix, otherwise exact total variation of declared policy weights',
                     'complete_shared_weight_certificate':True,'matched_overlap_separate_subpopulation':True,
                     'policies_selected_before_trial_but_hidden_from_socket_observer':True,
                     'weights':'declared finite lab replay, independent of observed CPU sample frequencies',
                     'same_stop_seed_and_predicate':True,'new_native_acquisitions':0,'production_probability':None}}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sources',type=Path,default=HERE.parents[1])
    p.add_argument('--branch-dir',type=Path,help='separate complete branching-prefix-reservation directory')
    p.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    p.add_argument('--check',action='store_true')
    a=p.parse_args()
    if not a.verus:
        p.error('source scripts/env.sh or pass --verus')
    root=a.sources.resolve()
    with tempfile.TemporaryDirectory(prefix='paired-receipt-policy-') as w:
        record=evidence(root,(a.branch_dir or (root/BRANCH).parent).resolve(),a.verus.resolve(),Path(w))
    s=json.dumps(record,indent=2,sort_keys=True)+'\n'
    if a.check:
        require(s==(HERE/'evidence.json').read_text(),'frozen proof or observations differ')
        print('Verified exact stopped policy advantage on both measured receipt profiles')
    else:
        print(s,end='')


if __name__=='__main__':
    main()
