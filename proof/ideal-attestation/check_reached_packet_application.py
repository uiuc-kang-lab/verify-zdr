#!/usr/bin/env python3
"""Verify the two full public bootstrap laws and their retained application continuations."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_public_context_bootstrap as context
import check_retained_packet_driver as retained

base = retained.prior
joint = retained.joint
HERE, ROOT = retained.HERE, retained.ROOT
DRIVER = HERE / 'reached_packet_driver.rs'
APPLICATION = HERE / 'reached_packet_application.rs'
FIXTURE = HERE / 'reached_packet_fixture.rs'
VECTORS = HERE / 'reached_packet_vectors.rs'
PINS = {
    HERE/'retained_packet_driver_evidence.json': 'd1e17ba9013bd4137e581cc95bd42e68dec5b97667a1f724012d53e11361fb06',
    HERE/'public_context_bootstrap_evidence.json': '6a89065d06600fa323c972e0381290e970903cc813c7dcb3d30ebf1651b8853d',
}
CASES = (
    (DRIVER, 'reached_driver', 'charge', 'undercharge_a_reached_channel',
     'query_driver::cap(packet_instance::port(j),e as nat,c as nat)<=#[trigger]budget.counts[j]',
     '0<=#[trigger]budget.counts[j]'),
    (DRIVER, 'reached_driver', 'finish', 'ignore_the_public_handoff',
     'if r.ready && R::open(local){', 'if r.ready {'),
    (DRIVER, 'reached_driver', 'finish', 'drop_closed_vote_complement',
     'flip!=R::final_prefix(local)', 'R::final_prefix(local)'),
    (DRIVER, 'reached_driver', 'acquire', 'claim_all_attempts_were_ready',
     'let ready=matches!(status,Status::Ready(_))', 'let ready=true'),
    (APPLICATION, 'reached_application', 'point', 'reset_the_scheduler_at_handoff',
     '(continuation.initial)(self.start(e))',
     '(continuation.initial)((e.1,Snapshot::empty(self.cfg.e,self.cfg.c),(self.extract)(e).1))'),
    (APPLICATION, 'reached_application', 'point', 'replace_remaining_challenger_words',
     '(continuation.initial)(self.start(e))',
     '(continuation.initial)((e.1,(self.extract)(e).0,Seed{inner:(self.extract)(e).1.inner,words:Seq::empty()}))'),
    (APPLICATION, 'reached_application', 'tally', 'identify_only_total_bootstrap_weight',
     'same(pushforward(xs,proj),pushforward(p.actual(own),|e:End<S,V>|self.start(e)))',
     'weight(xs)==weight(p.actual(own))'),
    (APPLICATION, 'reached_application', 'complete', 'forget_the_second_arm_sampler',
     'right.arm.game==hi.sampler()', 'true'),
    (APPLICATION, 'reached_application', 'complete', 'drop_reverse_signed_allowance',
     '&& signed(no,yes,w,reported(r.counts,r.nums),r.den)', '&& true'),
    (APPLICATION, 'reached_application', 'complete', 'omit_restriction_to_survivors',
     'arms+least(matched*q,global+bad*q)', 'arms+least(matched*q,global)'),
)


def parents(v):
    retained.parents(v)
    for path, pin in PINS.items():
        if retained.sha(path) != pin:
            raise ValueError('different prerequisite ' + path.name)
        saved = json.loads(path.read_bytes())
        for group in ('parents_sha256', 'inputs_sha256'):
            for name, digest in saved[group].items():
                if retained.sha(ROOT/name) != digest:
                    raise ValueError('different prerequisite input ' + name)
        for name, digest in saved['tools_sha256'].items():
            if retained.sha(v.parent/name) != digest:
                raise ValueError('different tool ' + name)


PROFILE_PATH = 'proof/noise-packets/header_deadline_profile.rs'
PROFILE_CASES = """
        let event=|x:Attempt|if matches(x,Some(offer)){1nat}else{0nat};
        let w=rows.last().1;
        assert(rows.last()==rows[i] && obs.last()==obs[i]);
        assert(hit(rows,Some(offer))==hit(rows.drop_last(),Some(offer))+w*event(a));
        if starts(offer,obs[i].chunk@){
            assert(event(a)==1);assert(w*event(a)==w) by(nonlinear_arith) requires event(a)==1;
        }else{
            assert(event(a)==0);assert(w*event(a)==0) by(nonlinear_arith) requires event(a)==0;
        }"""

def restored_profile(bundle):
    import hashlib
    profile = bundle/'measured'/PROFILE_PATH
    result = profile.read_text()
    if result.count(PROFILE_CASES) != 1:
        raise ValueError('missing inherited profile proof supplement')
    digest = hashlib.sha256(result.replace(PROFILE_CASES,'').encode()).hexdigest()
    pin = json.loads((HERE/'retained_packet_driver_evidence.json').read_bytes())['staged_experiment_sha256'][PROFILE_PATH]
    if digest != pin:
        raise ValueError('different inherited profile after proof erasure')
    return {PROFILE_PATH:digest}


def stage(parent):
    entry = retained.stage(parent)
    expected = json.loads((HERE/'retained_packet_driver_evidence.json').read_bytes())
    if joint.staged_sources(parent/'measured') != expected['staged_experiment_sha256']:
        raise ValueError('different retained continuation')
    # Explicitly split the original indicator product. The frozen theorem and its
    # executable dependencies are untouched. The combined module changes SMT term order.
    profile = parent/'measured'/PROFILE_PATH
    before = profile.read_text()
    anchor = 'assert(starts(offer,obs[i].chunk@)==matches(a,Some(offer)));'
    if before.count(anchor) != 1:
        raise ValueError('different profile mass proof')
    after = before.replace(anchor, anchor+PROFILE_CASES)
    if after.replace(PROFILE_CASES,'') != before:
        raise ValueError('different profile after removing the proof supplement')
    profile.write_text(after)
    restored_profile(parent)
    with entry.open('a') as source:
        for article in (context.ARTICLE, DRIVER, APPLICATION, FIXTURE):
            shutil.copyfile(article, entry.with_name(article.name))
            source.write(f'\ninclude!("{article.name}");\n')
    return entry


def driver(w,v):
    entry = w/'reached_query_driver.rs'
    base.packet.packet.stage_driver(entry)
    old = '#[verifier::rlimit(20)]\n    pub proof fn next('
    source = entry.read_text()
    if source.count(old) != 1:
        raise ValueError('different scheduler proof limit')
    source = source.replace(old, old.replace('(20)', '(80)'))
    # Compare the base plus retained supplement to its pinned image.
    entry.write_text(source + '\n' + retained.SLOTS.read_text())
    parent = json.loads((HERE/'retained_packet_driver_evidence.json').read_bytes())
    if retained.sha(entry) != parent['staged_query_driver_sha256']:
        raise ValueError('different retained scheduler')
    entry.write_text(source + '\n' + context.SLOTS.read_text() + '\n' + retained.SLOTS.read_text())
    return joint.private.cp.strict([v,'--crate-type','lib','--crate-name','query_driver','--num-threads','1',
        '--triggers-mode','silent','--no-cheating','--compile','--export',w/'query_driver.vir','--out-dir',w,entry],w)


def flags(w, v):
    args = retained.flags(w, v)
    args[args.index('--crate-name')+1] = 'reached_packet_application'
    return args


def controls(w, v, entry):
    results = {}
    for file, module, function, name, old, new in CASES:
        dst = entry.with_name(file.name)
        text = dst.read_text()
        if text.count(old) != 1:
            raise ValueError('mutation anchor changed ' + name)
        dst.write_text(text.replace(old, new))
        try:
            code, log = joint.private.cp.capture([*flags(w,v),'--verify-only-module',module,
                                                 '--verify-function','*'+function,entry],w,ok=False)
        finally:
            dst.write_text(text)
        failure = re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',log,re.M)
        if not code or not failure or file.name+':' not in log or not re.search(
            r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(
            r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I):
            raise ValueError('control did not fail semantically: '+name+'\n'+log)
        results[name] = failure[1]
    return results


def replay(w, v):
    with tempfile.TemporaryDirectory(prefix='reached-vectors-',dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as tmp:
        exe = Path(tmp)/'vectors'
        joint.private.cp.capture(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols',
            '-L',f'dependency={w}','-L',f'dependency={v.parent}','--extern',f'vstd={v.parent}/libvstd.rlib','--extern',f'query_driver={w}/libquery_driver.rlib',
            '--extern',f'reached_packet_application={w}/libreached_packet_application.rlib',VECTORS,'-o',exe],w)
        _, out = joint.private.cp.capture([exe], w)
    if not out.startswith('16 same-context bootstrap and resume checks;'):
        raise ValueError('different runtime checks: '+out)
    return out.strip()


def evidence(w, v, counts, n_driver, n_article, negative, examples, bundle):
    parents(v)
    parent = json.loads((HERE/'retained_packet_driver_evidence.json').read_bytes())
    boot = json.loads((HERE/'public_context_bootstrap_evidence.json').read_bytes())
    middle = json.loads(base.PACKET.read_bytes())
    if boot['selected_game_sha256'] != middle['selected_game_sha256']:
        raise ValueError('public bootstrap selects a different packet process')
    if counts != parent['strict_addressed_prerequisites'] or counts != boot['strict_addressed_prerequisites']:
        raise ValueError('changed addressed prerequisites')
    sources = (Path(__file__).resolve(),Path(retained.__file__),Path(context.__file__),DRIVER,APPLICATION,FIXTURE,VECTORS)
    return {'parents_sha256':{str(k.relative_to(ROOT)):v for k,v in PINS.items()},
            'inputs_sha256':{str(f.relative_to(ROOT)):retained.sha(f) for f in sources},
            'tools_sha256':parent['tools_sha256'],'selected_game_sha256':middle['selected_game_sha256'],
            'strict_addressed_prerequisites':counts,'strict_extended_query_driver':n_driver,'strict_joined_article':n_article,
            'staged_experiment_sha256':joint.staged_sources(bundle/'measured'),
            'staged_query_driver_sha256':retained.sha(w/'reached_query_driver.rs'),
            'restored_staged_proof_sha256':restored_profile(bundle),
            'semantic_controls':negative,'typed_experiments':examples}


def verify(w, v):
    parents(v)
    counts = joint.dependencies(w,v)
    n_driver = driver(w,v)
    bundle = w/'reached'
    entry = stage(bundle)
    n = joint.private.cp.strict([*flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    return evidence(w,v,counts,n_driver,n,controls(w,v,entry),replay(w,v),bundle)


if __name__ == '__main__':
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    cli = args.parse_args()
    if not cli.verus:
        args.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='reached-application-') as tmp:
        print(json.dumps(verify(Path(tmp),cli.verus.resolve()),indent=2,sort_keys=True))
