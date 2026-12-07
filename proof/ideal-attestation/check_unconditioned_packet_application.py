#!/usr/bin/env python3
"""Check unpruned public/private packet provisioning and the whole application bound."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_measured_application as measured
import check_middle_packet_reduction as packet

ROOT, HERE = measured.ROOT, measured.HERE
ARTICLE = HERE/'unconditioned_packet_application.rs'
RUNTIME = HERE/'unconditioned_packet_application_runtime.rs'
VECTORS = HERE/'unconditioned_packet_application_vectors.py'
EXAMPLE = HERE/'unconditioned_packet_application_fixture.rs'
MEASURED = HERE/'measured_application_evidence.json'
PACKET = HERE/'middle_packet_reduction_evidence.json'
PINS = {MEASURED:'54cca1ff1cc4e1bf0df492a2b73a3396bda79c7e89c8c34373074109885f7f6e',
        PACKET:'ac8a9fdcf8639379e74e882f03f33117874f3d88947858a68ee2c143a057ebae'}
sha = measured.sha


def stage(w):
    base, _ = measured.joint.stage(w/'original')
    extra, _ = packet.stage(w/'packet')
    entry = measured.stage(w/'measured')
    expected = json.loads(MEASURED.read_bytes())
    if expected['staged_experiment_sha256'] != measured.joint.staged_sources(w/'measured'):
        raise ValueError('different measured prefix experiment')
    previous = json.loads(PACKET.read_bytes())
    if previous['staged_experiment_sha256'] != measured.joint.staged_sources(w/'packet'):
        raise ValueError('different selected packet experiment')
    prefix = base.read_text()
    if not extra.read_text().startswith(prefix) or not entry.read_text().startswith(prefix):
        raise ValueError('different common game root')
    for f in extra.parent.iterdir():
        target = entry.with_name(f.name)
        if f.is_file() and not target.exists():
            shutil.copyfile(f,target)
        elif f.is_file() and f.name != entry.name and f.read_bytes() != target.read_bytes():
            raise ValueError('different shared game dependency '+f.name)
    with entry.open('a') as output:
        output.write(extra.read_text()[len(prefix):])
        for f in (RUNTIME,ARTICLE,EXAMPLE):
            shutil.copyfile(f,entry.with_name(f.name))
            output.write(f'\ninclude!("{f.name}");\n')
    return entry


def flags(w,v):
    args = packet.flags(w,v)
    args[args.index('--crate-name')+1] = 'unconditioned_packet_application'
    return args

REPLAY = HERE/'unconditioned_packet_application_replay.rs'
RUNTIME_MOD = 'unconditioned_runtime'
MOD = 'unconditioned_packet'
CASES = (
    (ARTICLE,MOD,'no_handoffs','erase_divergent_empty_handoffs',
     'let cost=least(w,p.bad()*q);','let cost=0nat;'),
    (ARTICLE,MOD,'identification','use_only_equal_setup_weight',
     'forall|f:spec_fn(X)->nat|#[trigger]expectation(a,f)==expectation(b,f)','weight(a)==weight(b)'),
    (ARTICLE,MOD,'identification','sample_survivors_for_full_packet',
     'pushforward(p.actual(actual),|e:End<S,V>|self.project(e))','pushforward(p.setup(),|e:End<S,V>|self.project(e))'),
    (ARTICLE,MOD,'point','discard_public_bootstrap_history',
     '(self.cfg.draw)(e.1,i,b)','(self.cfg.draw)(Seq::empty(),i,b)'),
    (ARTICLE,MOD,'from_entropy','forget_which_program_is_complemented',
     'self.signal(p,g,flip)((project(x),b))','self.signal(p,g,false)((project(x),b))'),
    (ARTICLE,MOD,'transfer','omit_survivor_transfer_charge',
     'least(weight(p.setup())*q,global+q*p.bad())','least(weight(p.setup())*q,global)'),
    (ARTICLE,MOD,'transfer','lose_suffix_denominator_on_mismatch',
     'least(weight(p.setup())*q,global+q*p.bad())','least(weight(p.setup())*q,global+p.bad())'),
    (ARTICLE,MOD,'complete','drop_reference_prefix_charge',
     'let cost=least(w,q*p.bad()+tail);','let cost=least(w,tail);'),
    (ARTICLE,MOD,'complete','discard_reversed_signed_bound',
     '&& signed(no,yes,w,reported(r.counts,r.nums),r.den)','&& true'),
    (ARTICLE,MOD,'cumulative','charge_suffix_calls_only',
     'query_driver::calls(#[trigger]prior(x),packet_instance::port(j))+sched[j]<=#[trigger]report.counts[j]',
     'query_driver::calls(#[trigger]prior(x),packet_instance::port(j))==query_driver::calls(prior(x),packet_instance::port(j)) && sched[j]<=#[trigger]report.counts[j]'),
    (ARTICLE,MOD,'cumulative','assume_independent_lane_namespaces',
     'requires self.ordered(p,project,before),self.envelope(report,before)',
     'requires self.envelope(report,before)'),
    (RUNTIME,RUNTIME_MOD,'run','run_packet_after_denied_handoff',
     'if R::open(local){','if true{'),
    (RUNTIME,RUNTIME_MOD,'run','drop_complement_for_closed_prefix',
     '}else{flip!=R::final_prefix(local)}','}else{R::final_prefix(local)}'),
)


def parents(v):
    measured.parents(v)
    packet.parents(v)
    for p,h in PINS.items():
        if sha(p) != h:
            raise ValueError('changed predecessor '+p.name)
        data = json.loads(p.read_bytes())
        for group in ('inputs_sha256','parents_sha256'):
            for rel,digest in data[group].items():
                if sha(ROOT/rel) != digest:
                    raise ValueError('changed predecessor input '+rel)
        for name,digest in data['tools_sha256'].items():
            if sha(v.parent/name) != digest:
                raise ValueError('changed tool '+name)


def controls(w,v,entry):
    args = [arg for arg in flags(w,v) if arg != '--no-cheating']
    results = {}
    for article,module,method,label,old,new in CASES:
        target = entry.with_name(article.name)
        original = target.read_text()
        if original.count(old) != 1:
            raise ValueError('different semantic control '+label)
        target.write_text(original.replace(old,new))
        try:
            rc,out = measured.joint.private.cp.capture([*args,'--verify-only-module',module,
                                                      '--verify-function','*'+method,entry],w,ok=False)
        finally:
            target.write_text(original)
        error = re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',out,re.M)
        if (not rc or not error or target.name+':' not in out or
                not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?\b',out,re.M) or
                re.search(r'error\[E|resource limit|rlimit|timed? ?out|internal error',out,re.I)):
            raise ValueError('control did not reach its obligation '+label+'\n'+out)
        results[label] = error[1]
    return results


def vectors(w,v):
    from unconditioned_packet_application_vectors import check
    with tempfile.TemporaryDirectory(prefix='unpruned-vectors-',dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as dest:
        exe = Path(dest)/'vectors'
        measured.joint.private.cp.capture(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols',
            '-L',f'dependency={w}','-L',f'dependency={v.parent}',
            '--extern',f'unconditioned_packet_application={w}/libunconditioned_packet_application.rlib',REPLAY,'-o',exe],w)
        _,out = measured.joint.private.cp.capture([exe],w)
    return check(out.strip().splitlines())


def evidence(w,v,counts,driver,n,neg,examples,staging):
    parents(v)
    parent = json.loads(PACKET.read_bytes())
    if counts!=parent['strict_addressed_prerequisites'] or driver!=parent['strict_query_driver']:
        raise ValueError('different packet or addressed dependencies')
    inputs = (Path(__file__).resolve(),ARTICLE,RUNTIME,EXAMPLE,REPLAY,VECTORS,Path(packet.__file__),Path(measured.__file__))
    return {'parents_sha256':{str(p.relative_to(ROOT)):h for p,h in PINS.items()},
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in inputs},
            'tools_sha256':parent['tools_sha256'],'selected_game_sha256':parent['selected_game_sha256'],
            'staged_experiment_sha256':measured.joint.staged_sources(staging/'measured'),
            'strict_addressed_prerequisites':counts,'strict_query_driver':driver,'strict_joined_article':n,
            'semantic_controls':neg,'finite_experiments':examples}


def finish(w,v,counts,driver):
    dest = w/'unconditioned-application'
    entry = stage(dest)
    verified = measured.joint.private.cp.strict([*flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    return evidence(w,v,counts,driver,verified,controls(w,v,entry),vectors(w,v),dest)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args = parser.parse_args()
    if not args.verus:
        parser.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='unconditioned-packet-') as temp:
        w = Path(temp)
        v = args.verus.resolve()
        parents(v)
        result = finish(w,v,measured.joint.dependencies(w,v),packet.driver(w,v))
    print(json.dumps(result,sort_keys=True,indent=2))
