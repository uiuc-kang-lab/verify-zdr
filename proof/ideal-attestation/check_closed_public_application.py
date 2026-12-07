#!/usr/bin/env python3
"""Verify shared closed ballots in the actual two measured application transcript laws."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import check_measured_history_overlap as overlap

measured=overlap.measured
joint=measured.joint
HERE,ROOT=overlap.HERE,overlap.ROOT
BASE=HERE/'measured_history_overlap_evidence.json'
PINS={BASE:'224febd5d5839e7b46b8fba37665b3828dfdb9759da43b97e77920eb6cbddb89',
      overlap.PARENT:overlap.PIN}
ARTICLE=HERE/'closed_public_application.rs'
FIXTURE=HERE/'closed_public_application_fixture.rs'

def parents(v):
    measured.parents(v)
    for path,pin in PINS.items():
        overlap.checked(path,pin)
        receipt=json.loads(path.read_bytes())
        for name in ('inputs_sha256','parents_sha256'):
            for file,digest in receipt[name].items():
                overlap.checked(ROOT/file,digest)
        for tool,digest in receipt['tools_sha256'].items():
            overlap.checked(v.parent/tool,digest)


def stage(work):
    entry=measured.stage(work)
    parent=json.loads(overlap.PARENT.read_bytes())
    if joint.staged_sources(work)!=parent['staged_experiment_sha256']:
        raise ValueError('different whole measured application')
    history=json.loads(BASE.read_bytes())['staged_sources_sha256']
    for file,source in [('finite_oracle.rs',overlap.COUNTER),
                        ('device_prefix.rs',entry.with_name('device_prefix.rs')),
                        ('measured_application_endpoints.rs',entry.with_name('measured_application_endpoints.rs')),
                        (overlap.ARTICLE.name,overlap.ARTICLE)]:
        overlap.checked(source,history[file])
    with entry.open('a') as out:
        for path in (overlap.ARTICLE,ARTICLE,FIXTURE):
            shutil.copyfile(path,entry.with_name(path.name))
            out.write(f'\ninclude!("{path.name}");\n')
    return entry


CONTROLS=(
    (ARTICLE,'closed_public_application','arm','count_open_as_an_agreed_closed_ballot','!open(k) && test(k)==vote','test(k)==vote'),
    (ARTICLE,'closed_public_application','arm','ignore_the_closed_ballot_value','!open(k) && test(k)==vote','!open(k)'),
    (ARTICLE,'closed_public_application','listed','charge_only_half_the_unmatched_mass','let bound=(total-common) as nat*q;',
        'let bound=((total-common) as nat*q)/2;'),
    (ARTICLE,'closed_public_application','listed','substitute_an_open_reference_gate',
        'let c=cells::overlap(p.actual(left),p.actual(right),keys,|k:Seq<V>|!(p.handoff)(k));',
        'let c=cells::overlap(p.actual(left),p.actual(right),keys,p.handoff);'),
    (ARTICLE,'closed_public_application','listed','accept_duplicate_cell_keys','projects(p.kernel,right,false),keys.no_duplicates(),\n    ensures',
        'projects(p.kernel,right,false),\n    ensures'),
    (ARTICLE,'closed_public_application','represented','omit_reference_history_marginal','cells::represents(p.actual(left),a),cells::represents(p.actual(right),b),',
        'cells::represents(p.actual(left),a),'),
    (FIXTURE,'closed_public_example','four_tickets','give_the_left_closed_row_a_matching_protected_state',
        '(((false,false),(true,false)),3nat)','(((true,false),(true,false)),3nat)'),
)

def flags(w,v):
    return joint.flags(w,v)


def controls(w,v,entry):
    result={}
    for file,module,fun,label,old,new in CONTROLS:
        p=entry.with_name(file.name);original=p.read_text()
        if original.count(old)!=1:raise ValueError('changed negative control '+label)
        p.write_text(original.replace(old,new))
        try:
            rc,log=joint.private.cp.capture([*flags(w,v),'--verify-only-module',module,'--verify-function','*'+fun,entry],w,ok=False)
        finally:
            p.write_text(original)
        failed=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',log,re.M)
        if not rc or not failed or file.name+':' not in log or not re.search(
                r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(
                r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I):
            raise ValueError('control did not have a semantic failure '+label+'\n'+log)
        result[label]=failed[1]
    return result


def evidence(w,v,counts,n,negative,bundle):
    parents(v);parent=json.loads(overlap.PARENT.read_bytes())
    if counts!=parent['strict_addressed_prerequisites']:
        raise ValueError('different measured dependency counts')
    for p in (ARTICLE,FIXTURE,overlap.ARTICLE):
        overlap.checked(bundle/p.relative_to(ROOT),overlap.sha(p))
    files=(Path(__file__).resolve(),Path(overlap.__file__),Path(measured.__file__),ARTICLE,FIXTURE)
    return dict(parents_sha256={str(p.relative_to(ROOT)):h for p,h in PINS.items()},
        inputs_sha256={str(p.relative_to(ROOT)):overlap.sha(p) for p in files},
        tools_sha256=parent['tools_sha256'],strict_addressed_prerequisites=counts,strict_joined_article=n,
        staged_experiment_sha256=joint.staged_sources(bundle),semantic_controls=negative,
        verified_four_ticket_fixture={'total_prefix_mass':4,'coupled_first_difference':4,'matched_open':0,
            'matched_closed':0,'shared_closed_ballots':3,'positive_open_mass_each':1,
            'acceptance_probability_gap_upper':'1/4','fair_bit_guess_success_upper':'5/8'})


def verify(w,v):
    parents(v)
    counts=joint.dependencies(w,v);bundle=w/'joined';entry=stage(bundle)
    n=joint.private.cp.strict([*flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    return evidence(w,v,counts,n,controls(w,v,entry),bundle)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    opt=cli.parse_args()
    if not opt.verus:cli.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='closed-public-application-') as tmp:
        print(json.dumps(verify(Path(tmp),opt.verus.resolve()),indent=2,sort_keys=True))
