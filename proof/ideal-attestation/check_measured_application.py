#!/usr/bin/env python3
"""Replay the measured terminal sampler and joint private-observer application proof."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_joint_header_callback_bound as joint

HERE, ROOT = joint.HERE, joint.ROOT
sha = joint.private.sampling.sha
PINS = {
    HERE/'joint_header_callback_bound_evidence.json': 'fbbfcd8ce4df5b371377680c5bd93a07d8f860fdcb3235f7c93e77195aa539e8',
    HERE/'continuation-evidence.json': '3f19267649230fc16aa7498d56053f5d0fbad684a786aa0d2db5567e24ebbb63',
}
ENDPOINTS = HERE/'measured_application_endpoints.rs'
ARTICLE = HERE/'measured_application.rs'
VECTORS = HERE/'measured_application_vectors.py'


def parents(v):
    joint.parents(v)
    for p, digest in PINS.items():
        if sha(p) != digest:
            raise ValueError('changed predecessor '+p.name)
        data = json.loads(p.read_bytes())
        for name in ('parents_sha256','inputs_sha256','predecessor_receipts'):
            for rel, expected in data.get(name, {}).items():
                if sha(ROOT/rel) != expected:
                    raise ValueError('changed predecessor input '+rel)


def stage(work):
    entry, _ = joint.stage(work)
    original = json.loads((HERE/'joint_header_callback_bound_evidence.json').read_bytes())
    if joint.staged_sources(work) != original['staged_experiment_sha256']:
        raise ValueError('different joint experiment')
    # Both articles use identical finite_oracle.rs. Share that module instance.
    kernel = (HERE/'coupling.rs').read_text()
    old = '#[path = "../../tee/boundary/src/finite_oracle.rs"]\nmod finite_oracle;'
    if kernel.count(old) != 1:
        raise ValueError('changed finite law import')
    # Only the protected-state terminal evaluator is needed from the historical
    # public-observer composition. Copy its named definition verbatim.
    original = (HERE/'continuation.rs').read_text()
    evaluator = original[original.index('pub type Pay<'):original.index('// Recover the historical')]
    scale = original[original.index('proof fn scale<'):original.index('// The public tester')]
    norm = original[original.index('proof fn normalized_terminal<'):original.index('pub open spec fn mass<')]
    measured = entry.with_name('device_prefix.rs')
    measured.write_text(kernel.replace(old,'use crate::finite_oracle;')+'\nverus! {\n'+evaluator+norm+scale+'}\ninclude!("'+ENDPOINTS.name+'");\n')
    shutil.copyfile(ENDPOINTS,entry.with_name(ENDPOINTS.name))
    shutil.copyfile(ARTICLE,entry.with_name(ARTICLE.name))
    with entry.open('a') as output:
        output.write('\npub mod device_prefix;\ninclude!("'+ARTICLE.name+'");\n')
    return entry

# Each mutation changes an actual distribution, a private-observer boundary or a term
# in the positive theorem. A parsing failure or exhausted solver does not pass a control.
PREFIX_MOD = 'device_prefix::endpoints'
APP_MOD = 'measured_application'
CASES = (
    (ENDPOINTS, PREFIX_MOD, 'mass', 'ignore_protected_mismatch',
     'if r.0==r.1 {rest(', 'if r.0.1==r.1.1 {rest('),
    (ENDPOINTS, PREFIX_MOD, 'own_value', 'discard_stopped_device_tickets',
     'None=>seq![((s,h),power(w,n))],\n            Some(a)=>bind(own(s,a)',
     'None=>seq![((s,h),1nat)],\n            Some(a)=>bind(own(s,a)'),
    (ENDPOINTS, PREFIX_MOD, 'routed', 'resume_denied_public_prefix',
     'if (self.handoff)(e.1){seq![(e,1nat)]}else{Seq::empty()}', 'seq![(e,1nat)]'),
    (ENDPOINTS, PREFIX_MOD, 'bracket', 'waive_device_projection',
     'requires normalized(k,w),projects(k,own,arm),forall|e:End<S,V>|', 'requires normalized(k,w),forall|e:End<S,V>|'),
    (ARTICLE, APP_MOD, 'observation', 'discard_measured_history',
     'test:|h:History<P>|(self.test)(e.1,h)', 'test:|h:History<P>|(self.test)(Seq::empty(),h)'),
    (ARTICLE, APP_MOD, 'observation', 'drop_private_observer_history',
     'test:|h:History<P>|(self.test)(e.1,h)', 'test:|h:History<P>|(self.test)(e.1,Seq::empty())'),
    (ARTICLE, APP_MOD, 'observation', 'expose_unrun_suffix',
     '(e.1,if (p.handoff)(e.1){run(', '(e.1,if true{run('),
    (ARTICLE, APP_MOD, 'complete', 'use_public_match_as_device_identity',
     'projects(p.kernel,deployed,true),projects(p.kernel,reference,false),', 'projects(p.kernel,deployed,true),'),
    (ARTICLE, APP_MOD, 'complete', 'drop_suffix_mass_on_prefix_mismatch',
     'let cost=q*p.bad()+tail;', 'let cost=p.bad()+tail;'),
    (ARTICLE, APP_MOD, 'complete', 'use_game_on_all_matched_endpoints',
     'let common=trials(a.game,view.bind(),h,p.setup());', 'let common=trials(a.game,view.bind(),h,p.leaves());'),
    (ARTICLE, APP_MOD, 'complete', 'waive_shared_game_gap',
     'left.limit(p.setup(),n)+eps+right.limit(p.setup(),n)', 'left.limit(p.setup(),n)+right.limit(p.setup(),n)'),
)


def controls(w,v,entry):
    args = [arg for arg in joint.flags(w,v) if arg != '--no-cheating']
    results = {}
    for article, module, method, label, old, new in CASES:
        target = entry.with_name(article.name)
        original = target.read_text()
        if original.count(old) != 1:
            raise ValueError('different control anchor '+label)
        target.write_text(original.replace(old,new))
        try:
            rc,out = joint.private.cp.capture([*args,'--verify-only-module',module,'--verify-function','*'+method,entry],w,ok=False)
        finally:
            target.write_text(original)
        err = re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',out,re.M)
        if (not rc or not err or target.name+':' not in out or
                not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?\b',out,re.M) or
                re.search(r'error\[E|resource limit|rlimit|timed? ?out',out,re.I)):
            raise ValueError('mutation did not reach its obligation '+label+'\n'+out)
        results[label] = err[1]
    return results


def finish(w,v,counts):
    from measured_application_vectors import examples
    parents(v)
    prior = json.loads((HERE/'joint_header_callback_bound_evidence.json').read_bytes())
    if counts != prior['strict_addressed_prerequisites']:
        raise ValueError('changed addressed imports')
    dest = w/'measured-application'
    entry = stage(dest)
    verified = joint.private.cp.strict([*joint.flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    neg = controls(w,v,entry)
    # The parent's ordinary response writer executable supplies the same public frames.
    frames = joint.vectors(w,v)['ordinary_frames']
    if frames != prior['vectors']['ordinary_frames']:
        raise ValueError('changed ordinary source frames')
    inputs = (Path(__file__).resolve(),ENDPOINTS,ARTICLE,VECTORS,Path(joint.__file__),joint.VECTORS,
              HERE/'coupling.rs',HERE/'continuation.rs')
    return {'parents_sha256':{str(p.relative_to(ROOT)):h for p,h in PINS.items()},
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in inputs},
            'tools_sha256':prior['tools_sha256'],'staged_experiment_sha256':joint.staged_sources(dest),
            'strict_addressed_prerequisites':counts,'strict_joined_article':verified,'semantic_controls':neg,
            'ordinary_frames':frames,'finite_experiments':examples(frames)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args = parser.parse_args()
    if not args.verus:
        parser.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='measured-application-') as temp:
        w = Path(temp)
        v = args.verus.resolve()
        parents(v)
        result = finish(w,v,joint.dependencies(w,v))
    print(json.dumps(result,sort_keys=True,indent=2))
