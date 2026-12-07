#!/usr/bin/env python3
"""Verify the fixed shared-seed continuation certificate on both independent parent arms."""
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

from vectors import check_vectors

HERE = Path(__file__).resolve().parent
CHOICE = 'proof/final-byte-choice-coupling/evidence.json'
PREFIX = 'proof/application-prefix-coupling/evidence.json'
PINS = {CHOICE:'b241f0ff2ab90c0b24e26f752b094ee25321511991eb7538fe3ab48d5a8811f5',
        PREFIX:'b676c584822cb5946132c21d93d5e5bf4961352580b0c87cd7a12f8e25a38473'}
STAGED_OBSERVER = ('proof/ideal-attestation/joint_environment.rs', 'proof/ideal-attestation/joint_routing.rs',
                   'tee/boundary/src/finite_oracle.rs','proof/ideal-attestation/stopped_public_observer.rs',
                   'proof/ideal-attestation/stopped_public_observer_law.rs')
LAW_SOURCES = ('coupling.rs','budget.rs','application.rs')
CONTROLS = [
    ('reserve_zero_on_live_edge','full','if e == next(h,word) {tickets}','if e == next(h,word) {0}'),
    ('omit_exhaustion_level','full','depth + h.len() > word.len()','depth + h.len() >= word.len()'),
    ('discard_right_conditioning','full','deterministic(l,h,word), deterministic(r,h,word),',
     'deterministic(l,h,word), true,'),
    ('select_different_snow_action','fixture','let b = generated(snow,seed,policy,rule);',
     'let b = generated(snow,seed,|_,_|last_byte::Decision::Hold,rule);'),
    ('count_credit_for_unseen_test','weighted',
     'credited(chain(a,1),seed,rule,Seq::empty(),1,a.len()+1,|c:Cut<Event>|test(seed,c))',
     'credited(chain(a,1),seed,rule,Seq::empty(),1,a.len()+1,|_:Cut<Event>|true)'),
    ('split_indivisible_ticket','splitting_unit','fits(q0,1,2,1),fits(q1,1,2,1)',
     'fits(q0,2,2,1),fits(q1,2,2,1)'),
]


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bind(path, expected):
    require(sha(path) == expected, f'changed input {path}')


def tool(args, work, good=True):
    p = subprocess.run(args,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=360)
    if good:
        require(p.returncode == 0,p.stdout)
    return p


def stage(root, law_dir, work):
    for name in STAGED_OBSERVER:
        dest = work/name
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(root/name,dest)
    d = work/'proof/ideal-attestation'
    files = ('joint_environment.rs','stopped_public_observer.rs','stopped_public_observer_law.rs',
             'fixture.rs','application_prefix.rs','prefix_budget.rs','prefix_interface.rs','credit.rs')
    for src, dst in (((root/CHOICE).with_name('coupling.rs'),'fixture.rs'),(law_dir/'coupling.rs','application_prefix.rs'),
                     (law_dir/'budget.rs','prefix_budget.rs'),(HERE/'credit.rs','credit.rs')):
        shutil.copyfile(src,d/dst)
    # These two adjacent complete declarations are the interface consumed by
    # the separately checked full application theorem. Copy their source verbatim.
    full = (law_dir/'application.rs').read_text()
    start, end = 'pub open spec fn lost<','pub proof fn application<'
    require(full.count(start)==full.count(end)==1,'ambiguous application theorem')
    body = full[full.index(start):full.index(end)]
    require(body.count('pub open spec fn')==2 and 'pub open spec fn cert<' in body,'unexpected interface')
    (d/'prefix_interface.rs').write_text('pub mod prefix_application {\nuse super::*;\n'
        'use application_prefix::{Word,Tree,credited,valid};\nuse stopped_public_observer::{Cut,Rule};\n'
        'verus! {\n'+body+'}\n}\n')
    entry = d/'lib.rs'
    entry.write_text(''.join('include!("'+n+'");\n' for n in files))
    staged = {str(p.relative_to(work)):sha(p) for p in sorted(work.rglob('*.rs'))}
    return entry, staged


def verify(root, work, entry, verus):
    flags = [verus,'--crate-type','lib','--crate-name','last_byte_law','--edition','2021',
             '--num-threads','1','--triggers-mode','silent','--rlimit','60','--out-dir',work]
    log = tool([*flags,'--no-cheating','--compile',entry],work).stdout
    count = re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
    require(count and 'partial verification' not in log,log)
    tool(['rustc','--edition=2021','--extern',f'last_byte_law={work}/liblast_byte_law.rlib','-L',
          f'dependency={verus.parent}','-o',work/'compare',(root/CHOICE).with_name('compare.rs')],work)
    negative = {}
    path = entry.with_name('credit.rs')
    source = path.read_text()
    for key,fn,before,after in CONTROLS:
        # The differing-arm mutation changes only fixture's postcondition, never
        # its body or the later root_certificate theorem.
        if key == 'select_different_snow_action':
            lo, hi = source.index('pub proof fn fixture<'), source.index('}),\n{',source.index('pub proof fn fixture<'))
            fragment = source[lo:hi]
            require(fragment.count(before)==1,key)
            mutated = source[:lo]+fragment.replace(before,after)+source[hi:]
        else:
            require(source.count(before)==1,key)
            mutated = source.replace(before,after)
        path.write_text(mutated)
        try:
            p = tool([*flags,'--verify-only-module','final_byte_credit','--verify-function','*'+fn,entry],work,False)
        finally:
            path.write_text(source)
        diag = re.search(r'^error: (assertion failed|(?:postcondition|precondition) not satisfied)',p.stdout,re.M)
        require(p.returncode and diag and 'credit.rs:' in p.stdout
                and re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',p.stdout)
                and not re.search(r'error\[E|timed out|resource limit|internal error',p.stdout,re.I),key+'\n'+p.stdout)
        negative[key] = {'theorem':fn,'diagnostic':diag[1]}
    return int(count[1]), negative


def parent_choice(root):
    d = (root/CHOICE).parent
    sys.path.insert(0,str(d))
    spec=importlib.util.spec_from_file_location('frozen_final_byte_fixture',d/'check.py')
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def fixture(root, choice, work):
    mod = parent_choice(root)
    docs = mod.read_parents(root)
    n, s = docs[mod.NATIVE],docs[mod.SNOW]
    native, _ = mod.reader(root,mod.NATIVE,n)
    snow, _ = mod.reader(root,mod.SNOW,s)
    right = mod.build_arm(s['common_watched_word'],snow(s))
    require(mod.digest(mod.encoded(right)) == choice['snow_comparison_input_sha256'],'wrong Snow columns')
    result = {}
    for cpu,p in choice['profiles'].items():
        left = mod.build_arm(docs[mod.BASE]['profiles'][cpu]['cut']['watched_word'],native(n,cpu))
        require(mod.digest(mod.encoded(left)) == p['comparison_input_sha256'],'wrong native columns')
        require(mod.compare(work,left,right),'certify rejected independently generated arms')
        result[cpu] = check_vectors(left,right)
    require(set(result) == {'cortex-a53','max'},'changed CPU profiles')
    return result


def evidence(root, law_dir, work, verus):
    for pin, path in ((PINS[CHOICE],root/CHOICE),(PINS[PREFIX],law_dir/'evidence.json')):
        bind(path,pin)
    choice=json.loads((root/CHOICE).read_bytes())
    prefix=json.loads((law_dir/'evidence.json').read_bytes())
    require(choice['tools_sha256']==prefix['tools_sha256'],'different verification toolchains')
    for k,v in choice['tools_sha256'].items():
        bind(verus.parent/k,v)
    for k,v in choice['inputs_sha256'].items():
        bind(root/k,v)
    obs_name='proof/ideal-attestation/stopped_public_observer_evidence.json'
    bind(root/obs_name,choice['parents_sha256'][obs_name])
    require(choice['parents_sha256'][obs_name] == prefix['parents_sha256'][obs_name],'different stopped observations')
    observer=json.loads((root/obs_name).read_bytes())
    for n in STAGED_OBSERVER:
        bind(root/n,observer['inputs_sha256'][n])
    for n in LAW_SOURCES:
        bind(law_dir/n,prefix['inputs_sha256']['proof/application-prefix-coupling/'+n])
    return qualified(root, law_dir, choice, work, verus)


def qualified(root, law_dir, choice, work, verus):
    entry, staged=stage(root,law_dir,work)
    obligations,negative=verify(root,work,entry,verus)
    profiles=fixture(root,choice,work)
    inputs={'proof/final-byte-prefix-credit/'+n:sha(HERE/n) for n in ('README.md','check.py','vectors.py','credit.rs')}
    return {'schema':'final-byte-prefix-credit-v1','parents_sha256':PINS,'inputs_sha256':inputs,
            'tools_sha256':choice['tools_sha256'],'staged_sources_sha256':staged,'strict_verified':obligations,
            'semantic_controls':negative,'selected_client_sha256':choice['selected_client_sha256'],
            'comparison_arms_sha256':{'snow':choice['snow_comparison_input_sha256'],
                'native':{c:p['comparison_input_sha256'] for c,p in choice['profiles'].items()}},
            'profiles':profiles,'theorem':'final_byte_credit::root_certificate',
            'scope':{'certificate':'prefix_application::cert','residual':'prefix_application::lost',
                     'fixed_seed_prefix_residual':0,'stopping_rule':'any predicate of the shared seed and seen prefix',
                     'seed_law':'arbitrary finite common nonnegative integer weights',
                     'represented_host_inputs':['shared public seed','supplied 36-event prefix'],
                     'terminal_visible_only_at_completion':True,'hold_requires_exhaustion_edge':True,
                     'deterministic_attachment_all_integral_submasses':True,
                     'full_credit_for_arbitrary_mixed_attachment':False,
                     'deployment_trial_marginals_established':False,'production_probability':None}}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources',type=Path,default=HERE.parents[1])
    parser.add_argument('--law-dir',type=Path,help='separate checkout of the pinned application-prefix-coupling parent')
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if not args.verus:
        parser.error('source scripts/env.sh or pass --verus')
    root=args.sources.resolve()
    with tempfile.TemporaryDirectory(prefix='final-byte-credit-') as d:
        report=evidence(root,(args.law_dir or (root/PREFIX).parent).resolve(),Path(d),args.verus.resolve())
    encoded=json.dumps(report,sort_keys=True,indent=2)+'\n'
    if args.check:
        require(encoded==(HERE/'evidence.json').read_text(),'frozen evidence differs')
        print('Verified fixed-fixture full prefix credit on both profiles')
    else:
        print(encoded,end='')


if __name__ == '__main__':
    main()
