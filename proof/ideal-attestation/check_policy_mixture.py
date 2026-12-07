#!/usr/bin/env python3
"""Replay both policy-mixture articles with the full represented-setup theorem."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_represented_setup as parent
import policy_mixture
from policy_mixture_vectors import vectors

HERE, ROOT = parent.HERE, parent.ROOT
ARTICLE = HERE/'policy_mixture.rs'
APPLICATION = HERE/'policy_mixture_application.rs'
PINS = {
    HERE/'represented_setup_evidence.json': 'a6363fec7a0b4461ac6f11be7eb24f56daa0704bf35fb2b7c42f72184b053cb9',
    HERE/'application_bound_evidence.json': 'af2ed343f1ef0b514c5063a145de9c94fe113fbf68fc753f1bc6652118e8223e',
}
sha = parent.prior.retained.sha


def parents(v):
    parent.parents(v)
    for path, digest in PINS.items():
        if sha(path) != digest:
            raise ValueError('different predecessor '+path.name)
        doc = json.loads(path.read_bytes())
        for name, expected in (doc['parents_sha256'] | doc['inputs_sha256']).items():
            if sha(ROOT/name) != expected:
                raise ValueError('different predecessor input '+name)
        for name, expected in doc.get('tools_sha256', {}).items():
            if sha(v.parent/name) != expected:
                raise ValueError('different pinned verifier '+name)
    return json.loads((HERE/'represented_setup_evidence.json').read_bytes())


def stage(bundle, receipt):
    entry = parent.stage(bundle)
    if parent.prior.joint.staged_sources(bundle/'measured') != receipt['staged_experiment_sha256']:
        raise ValueError('different represented application experiment')
    with entry.open('a') as out:
        for path in (ARTICLE,APPLICATION):
            shutil.copyfile(path,entry.with_name(path.name))
            out.write(f'\ninclude!("{path.name}");\n')
    return entry


CASES = (
    (ARTICLE,'policy_mixture','change_weight','pool_raw_seed_tickets','(e.0,e.1*r(e.0))','(e.0,e.1)'),
    (ARTICLE,'policy_mixture','integral','resample_the_reference_seed','bind(refined(seeds,r),|k:K|pushforward','bind(if arm {refined(seeds,r)} else {seeds},|k:K|pushforward'),
    (ARTICLE,'policy_mixture','construct','lose_a_previous_refinement','else {(p.1)(a)*w(k)}','else {(p.1)(a)}'),
    (ARTICLE,'policy_mixture','arm_mass','skip_equal_per_seed_mass','weight(g(k).rows(arm))==g(k).tickets,\n    ensures weight(mixed','true,\n    ensures weight(mixed'),
    (ARTICLE,'policy_mixture','complete','discard_conditional_cost_refinement','expectation(seeds,|k:K|r(k)*g(k).cost)','expectation(seeds,|k:K|g(k).cost)'),
    (ARTICLE,'policy_mixture','complete','waive_reverse_conditional_gap','&&& x<=y+self.cost && y<=x+self.cost','&&& x<=y+self.cost'),
    (ARTICLE,'policy_mixture','hidden','erase_the_public_prefix_with_the_seed','pushforward(rows,|z:Tagged<K,V,P>|z.1)','pushforward(rows,|z:Tagged<K,V,P>|(Seq::empty(),z.1.1))'),
    (APPLICATION,'policy_mixture_application','per_seed','allow_distinct_conditional_policies','p.total()>0,D::policy()==E::policy(),','p.total()>0,'),
    (APPLICATION,'policy_mixture_application','per_seed','claim_a_free_positive_fiber','tickets:w,cost:least(w,cost)','tickets:w,cost:0nat'),
)


def controls(w,v,entry):
    result = {}
    for path,module,fn,label,before,after in CASES:
        target = entry.with_name(path.name)
        src = target.read_text()
        if src.count(before) != 1:
            raise ValueError('ambiguous mutation '+label)
        target.write_text(src.replace(before,after))
        try:
            flags = [x for x in parent.prior.flags(w,v) if x!='--no-cheating']
            rc, log = parent.prior.joint.private.cp.capture(
                [*flags,'--verify-only-module',module,'--verify-function','*'+fn,entry],w,ok=False)
        finally:
            target.write_text(src)
        err = re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied|requires not satisfied)$',log,re.M)
        if (not rc or not err or path.name+':' not in log
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I)):
            raise ValueError('expected a failed semantic obligation '+label+'\n'+log)
        result[label] = err[1]
    return result


def finish(w,v,entry,counts,driver,receipt):
    if counts!=receipt['strict_addressed_prerequisites'] or driver!=receipt['strict_extended_query_driver']:
        raise ValueError('different checked prerequisite obligations')
    if sha(w/'multi_query_driver.rs')!=receipt['staged_query_driver_sha256']:
        raise ValueError('different extended query driver')
    count = parent.prior.joint.private.cp.strict([*parent.prior.flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    if count<=receipt['strict_joined_article']:
        raise ValueError('missing policy mixture obligations')
    neg = controls(w,v,entry)
    stage_hashes = parent.prior.joint.staged_sources(w/'represented'/'measured')
    for path in (ARTICLE,APPLICATION):
        if stage_hashes[str(path.relative_to(ROOT))] != sha(path):
            raise ValueError('different checked policy mixture article')
    inputs = [Path(__file__).resolve(), Path(parent.__file__), ARTICLE,APPLICATION,Path(policy_mixture.__file__),
              HERE/'policy_mixture_vectors.py', HERE/'policy_mixture.md', HERE/'check_application_bound.py',HERE/'replay_application_bound.py']
    return dict(inputs_sha256={str(p.relative_to(ROOT)):sha(p) for p in inputs},
                parents_sha256={str(p.relative_to(ROOT)):h for p,h in PINS.items()},tools_sha256=receipt['tools_sha256'],
                strict_addressed_prerequisites=counts,strict_extended_query_driver=driver,strict_joined_article=count,
                staged_experiment_sha256=stage_hashes,staged_query_driver_sha256=sha(w/'multi_query_driver.rs'),
                semantic_controls=neg,conditional_integer_examples=vectors())


def verify(w,v):
    receipt = parents(v)
    counts = parent.prior.joint.dependencies(w,v)
    driver = parent.base.seq.setup.driver(w,v)
    return finish(w,v,stage(w/'represented',receipt),counts,driver,receipt)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    opts=cli.parse_args()
    if not opts.verus:
        cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='policy-mixture-') as temp:
        res=verify(Path(temp),opts.verus.resolve())
    print(json.dumps(res,sort_keys=True,indent=2))
