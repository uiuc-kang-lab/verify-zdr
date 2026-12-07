#!/usr/bin/env python3
"""Verify the adaptive sequential setup and the reached full application bound together."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_multi_context_setup as setup
import check_reached_packet_application as prior

HERE, ROOT = prior.HERE, prior.ROOT
DRIVER = HERE / 'sequential_packet_driver.rs'
APPLICATION = HERE / 'sequential_packet_application.rs'
FIXTURE = HERE / 'sequential_packet_fixture.rs'
VECTORS = HERE / 'sequential_packet_vectors.rs'
REACHED = HERE / 'reached_packet_application_evidence.json'
SETUP = HERE / 'multi_context_setup_evidence.json'
PINS = {REACHED: '36e79109fd40517447710fb0f5abe82bed5f6678912731b8abcac3aff805f0f7',
        SETUP: '607d3b5fd0cc60f15f4818166e887179ec4a41fbe0412951ec1a61eb922cc03c'}
CASES = (
    (DRIVER, 'sequential_driver', 'finish', 'ignore_sequence_gate',
     'if R::open(history) {', 'if true {'),
    (DRIVER, 'sequential_driver', 'finish', 'invert_closed_prefix_vote',
     'flip!=R::final_prefix(history)', 'flip==R::final_prefix(history)'),
    (DRIVER, 'sequential_driver', 'finish', 'discard_the_prefix_queue',
     '(vote,r.queue)', '(vote,PublicQueue{calls:Vec::new()})'),
    (DRIVER, 'sequential_driver', 'acquire', 'replace_initial_word_stack',
     'let ghost initial=Seed{inner:port.state(),words:words@}', 'let ghost initial=Seed{inner:port.state(),words:Seq::empty()}'),
    (DRIVER, 'sequential_driver', 'acquire', 'shorten_the_policy_horizon',
     'setup::run(policy,issuer,book,&mut driver,&mut queue,&mut sealed,limit)',
     'setup::run(policy,issuer,book,&mut driver,&mut queue,&mut sealed,0)'),
    (DRIVER, 'sequential_driver', 'shared_setup', 'allow_different_public_policies',
     'requires D::policy()==E::policy(),D::limit()==E::limit(),', 'requires D::limit()==E::limit(),'),
    (DRIVER, 'sequential_driver', 'shared_setup', 'allow_different_public_horizons',
     'requires D::policy()==E::policy(),D::limit()==E::limit(),', 'requires D::policy()==E::policy(),'),
    (FIXTURE, 'sequential_fixture', 'public', 'open_on_terminal_refusal',
     'matches!(t.end,End::Terminal){2u16}', 'matches!(t.end,End::Terminal){1u16}'),
    (APPLICATION, 'sequential_application', 'complete', 'drop_second_joint_endpoint_law',
     '&& hi.aligned(p,reference,ys,y)', '&& true'),
    (APPLICATION, 'sequential_application', 'complete', 'drop_reverse_signed_bound',
     '&& signed(no,yes,w,reported(r.counts,r.nums),r.den)', '&& true'),
)

def read(path):
    return json.loads(path.read_bytes())


def parents(v):
    prior.parents(v)
    for path, pin in PINS.items():
        if prior.retained.sha(path) != pin:
            raise ValueError('different prerequisite ' + path.name)
        receipt = read(path)
        for name, digest in (receipt['parents_sha256'] | receipt['inputs_sha256']).items():
            if prior.retained.sha(ROOT / name) != digest:
                raise ValueError('different prerequisite input ' + name)
        for name, digest in receipt['tools_sha256'].items():
            if prior.retained.sha(v.parent / name) != digest:
                raise ValueError('different tool ' + name)


def complete_proof():
    anchor = 'pub proof fn complete<'
    before = prior.APPLICATION.read_text().split(anchor)[1]
    after = APPLICATION.read_text().split(anchor)[1]
    changes = (
        ('E:Draw<V,F,Q,Machine>>', 'E:Draw<V,F,Q,Machine,Script=D::Script,Format=D::Format>>'),
        ('    requires normalized(p.kernel', '    requires D::policy()==E::policy(),D::limit()==E::limit(),\n        normalized(p.kernel'),
    )
    restored = after
    for old, new in changes:
        if restored.count(new) != 1:
            raise ValueError('unexpected sequential theorem signature')
        restored = restored.replace(new, old)
    if restored != before:
        raise ValueError('transfer theorem changed beyond the shared sequence signature')
    return hashlib.sha256((anchor + before).encode()).hexdigest()


def stage(bundle):
    complete_proof()
    entry = prior.stage(bundle)
    if prior.joint.staged_sources(bundle/'measured') != read(REACHED)['staged_experiment_sha256']:
        raise ValueError('different complete application predecessor')
    setup.strengthen_bootstrap(entry.with_name(prior.context.ARTICLE.name))
    with entry.open('a') as destination:
        for path in (setup.ARTICLE, DRIVER, APPLICATION, FIXTURE):
            shutil.copyfile(path, entry.with_name(path.name))
            destination.write(f'\ninclude!("{path.name}");\n')
    return entry


def verify_targets(w,v,entry):
    results = {}
    for file, module, function, name, old, new in CASES:
        path = entry.with_name(file.name)
        base = path.read_text()
        if base.count(old) != 1:
            raise ValueError('ambiguous mutation ' + name)
        path.write_text(base.replace(old,new))
        try:
            args = [*prior.flags(w,v),'--verify-only-module',module,'--verify-function','*'+function,entry]
            code, log = prior.joint.private.cp.capture(args,w,ok=False)
        finally:
            path.write_text(base)
        fail = re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',log,re.M)
        if not code or not fail or file.name+':' not in log or not re.search(
                r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M) or re.search(
                r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I):
            raise ValueError('invalid semantic control ' + name+'\n'+log)
        results[name] = fail[1]
    return results


def replay(w,v):
    with tempfile.TemporaryDirectory(prefix='sequence-app-vectors-',dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as tmp:
        exe = Path(tmp)/'vectors'
        prior.joint.private.cp.capture(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols',
            '-L',f'dependency={w}','-L',f'dependency={v.parent}','--extern',f'vstd={v.parent}/libvstd.rlib',
            '--extern',f'query_driver={w}/libquery_driver.rlib','--extern',f'reached_packet_application={w}/libreached_packet_application.rlib',
            VECTORS,'-o',exe],w)
        _, output = prior.joint.private.cp.capture([exe],w)
    if not output.startswith('28 sequential application checks;'):
        raise ValueError('unexpected native vector result ' + output)
    return output.strip()


def evidence(w,v,counts,driver,article,controls,examples,bundle):
    parents(v)
    old, multi = read(REACHED), read(SETUP)
    if counts != old['strict_addressed_prerequisites'] or counts != multi['strict_addressed_prerequisites']:
        raise ValueError('different addressed prerequisites')
    if multi['selected_game_sha256'] != old['selected_game_sha256']:
        raise ValueError('different selected packet process')
    if prior.retained.sha(w/'multi_query_driver.rs') != multi['staged_query_driver_sha256']:
        raise ValueError('different cumulative scheduler')
    staged = prior.joint.staged_sources(bundle/'measured')
    def staged_path(p):
        return str(p.relative_to(ROOT))

    path = staged_path(prior.context.ARTICLE)
    for name in (path,staged_path(setup.ARTICLE)):
        if multi['staged_experiment_sha256'][name] != staged[name]:
            raise ValueError('different source-checked cumulative bootstrap ' + name)
    for source in (setup.ARTICLE,DRIVER,APPLICATION,FIXTURE):
        if staged[staged_path(source)] != prior.retained.sha(source):
            raise ValueError('checked source changed during replay ' + source.name)
    if old['staged_experiment_sha256'][path] != multi['restored_bootstrap_sha256']:
        raise ValueError('different restored public bootstrap')
    if driver != multi['strict_query_driver']:
        raise ValueError('different cumulative scheduler count')
    inputs = (Path(__file__).resolve(),Path(prior.__file__),Path(setup.__file__),DRIVER,APPLICATION,FIXTURE,VECTORS)
    return {'parents_sha256':{str(p.relative_to(ROOT)):h for p,h in PINS.items()},
            'inputs_sha256':{str(p.relative_to(ROOT)):prior.retained.sha(p) for p in inputs},
            'tools_sha256':old['tools_sha256'],'selected_game_sha256':old['selected_game_sha256'],
            'strict_addressed_prerequisites':counts,'strict_extended_query_driver':driver,'strict_joined_article':article,
            'staged_query_driver_sha256':multi['staged_query_driver_sha256'],'staged_experiment_sha256':staged,
            'restored_staged_proof_sha256':{path:old['staged_experiment_sha256'][path],**prior.restored_profile(bundle)},
            'restored_complete_theorem_sha256':complete_proof(),'semantic_controls':controls,'typed_experiments':examples}


def verify(w,v):
    parents(v)
    counts = prior.joint.dependencies(w,v)
    ndriver = setup.driver(w,v)
    bundle = w/'sequence'
    entry = stage(bundle)
    n = prior.joint.private.cp.strict([*prior.flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    return evidence(w,v,counts,ndriver,n,verify_targets(w,v,entry),replay(w,v),bundle)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    opts = parser.parse_args()
    if not opts.verus:
        parser.error('supply --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='sequential-application-') as tmp:
        print(json.dumps(verify(Path(tmp),opts.verus.resolve()),indent=2,sort_keys=True))
