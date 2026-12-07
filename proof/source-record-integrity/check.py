#!/usr/bin/env python3
"""Verify source-derived record attribution and per-key prefix accounting."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LAYOUT = runpy.run_path(str(HERE / 'stage.py'))
ENDPOINT, GAME = LAYOUT['ENDPOINT'], LAYOUT['GAME']
UPSTREAM = runpy.run_path(str(ENDPOINT / 'check.py'))
RUN = UPSTREAM['RUN']
CONTROLS = (
    ('use request bytes as the watched response', 'source_record_ledger', 'positions',
     'Slot::ClientOpen => opening(s.session,false,s.client.inbound)',
     'Slot::ClientOpen => opening(s.session,false,s.client.outbound)'),
    ('drop an unrelated query from the original occurrence', 'source_record_ledger', 'positions',
     'Slot::Other(e) => e,', 'Slot::Other(e) => opening(s.session,false,s.client.inbound),'),
    ('ignore opposite-direction identical-key origins', 'source_record_integrity', 'equal_key_cross_direction',
     '&&& different(plan,i,response)', '&&& different(plan,i,response) && prior[i].label==e.label'),
    ('count a suffix seal as preceding the accepted open', 'source_record_integrity', 'equal_future_seal',
     'game::fresh(h.take(1),h[1]) && game::prior_seal(h,h[1],3)',
     '!game::fresh(h.take(1),h[1]) && game::prior_seal(h,h[1],3)'),
    ('declare integrity success after prior exposure', 'source_record_integrity', 'fixed_budget',
     'verdict.unwrap().last_win==!game::disclosed(prior,key)', 'verdict.unwrap().last_win'),
    ('discard all unrelated oracle answer checks', 'source_record_integrity', 'actual_prefix',
     'game::genuine::<M>(plan[i]->Other_0)', 'true'),
    ('require a service response when explaining client acceptance', 'source_record_integrity', 'classify',
     '(response || src.service.is_some()) && !has_prior_peer', 'src.service.is_some() && !has_prior_peer'),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree(lib):
    return {str(p.relative_to(lib.parent)): sha(p) for p in sorted(lib.parent.rglob('*.rs'))}


def stage(work):
    return LAYOUT['stage'](work)


def tool_pins():
    # The first parent already pins this immutable endpoint predecessor.
    predecessor = ENDPOINT.parent / 'interrupted-client-exchange' / 'evidence.json'
    if sha(predecessor) != UPSTREAM['PARENT_SHA']:
        raise ValueError('changed verifier source receipt')
    return json.loads(predecessor.read_bytes())['tools_sha256']


def qualify(verus, work):
    lib = stage(work)
    initial = tree(lib)
    pins = tool_pins()
    if any(sha(verus.parent / name) != digest for name,digest in pins.items()):
        raise ValueError('different verifier tool package')
    flags = [verus,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    positive = RUN['strict']([*flags,'--no-cheating',lib],work)
    controls = {}
    for name, module, function, before, after in CONTROLS:
        path = lib.with_name(module+'.rs')
        text = path.read_text()
        path.write_text(RUN['once'](text,before,after))
        try:
            code, log = RUN['capture']([*flags,'--verify-only-module',module,'--verify-function','*'+function,lib],
                                       work,ok=False)
        finally:
            path.write_text(text)
        errors = sorted(set(re.findall(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',log,re.M)))
        if (not code or not errors or module+'.rs:' not in log
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'timeout|timed out|rlimit|resource limit|error\[E',log,re.I)):
            raise ValueError('unexpected semantic control result for '+name+'\n'+log)
        controls[name] = {'function':module+'::'+function,'errors':errors}
    if tree(lib) != initial:
        raise ValueError('stage not restored after mutations')
    return {'strict_verus_obligations':positive,'semantic_controls':controls,'staged_modules_sha256':initial,
            'tools_sha256':pins,'verus_threads':1}


def assemble(work, qualified):
    pins = json.loads((HERE/'parents.json').read_bytes())
    names = {str((p/'evidence.json').relative_to(ROOT)) for p in (ENDPOINT,GAME)}
    if set(pins) != names:
        raise ValueError('missing parent')
    parents = {}
    for p in (ENDPOINT,GAME):
        receipt = p/'evidence.json'
        if sha(receipt) != pins[str(receipt.relative_to(ROOT))]:
            raise ValueError('changed parent '+p.name)
        record = json.loads(receipt.read_bytes())
        for name,digest in (record['inputs_sha256'] | record['parents_sha256']).items():
            if sha(ROOT/name) != digest:
                raise ValueError('changed parent input '+name)
        independent = runpy.run_path(str(p/'stage.py'))['stage'](work/p.name)
        if record['staged_modules_sha256'] != tree(independent):
            raise ValueError('different independent parent stage '+p.name)
        parents[p.name] = (independent,record)
    lib = stage(work/'combined')
    full = tree(lib)
    if full != qualified['staged_modules_sha256']:
        raise ValueError('different final program from the strictly checked one')
    client, endpoint = parents[ENDPOINT.name]
    _, game = parents[GAME.name]
    added = ('causal_record_authentication.rs','causal_record_source.rs','source_record_ledger.rs','source_record_integrity.rs')
    if set(full) != set(endpoint['staged_modules_sha256']) | set(added):
        raise ValueError('unexpected combined module inventory')
    for name,digest in endpoint['staged_modules_sha256'].items():
        if name!='lib.rs' and full[name]!=digest:
            raise ValueError('altered endpoint article '+name)
    for name in (*added[:2],'traffic.rs'):
        if full[name]!=game['staged_modules_sha256'][name]:
            raise ValueError('different authenticated numerical article '+name)
    decls=''.join('\n#[cfg(verus_keep_ghost)] pub mod '+name[:-3]+';\n' for name in added)
    if lib.read_text()!=client.read_text()+decls:
        raise ValueError('different merged module registration')
    files = [p for p in HERE.iterdir() if p.suffix in ('.py','.rs','.md')]+[HERE/'parents.json']
    return {**qualified,'schema':1,'parents_sha256':pins,
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files},
            'attribution':'source_record_integrity::attribute',
            'fixed_budget':'source_record_integrity::fixed_budget',
            'materialization':'source_record_ledger::ledger',
            'source_guards':['two valid endpoint capabilities','matched Noise pair','local reached provider operations'],
            'chronology':['side-local source order','faithful ordering and coverage of unobserved environment calls',
                          'service open and seal watched only when its response attempt exists'],
            'uniform_or_secret_keys_assumed':False,'numerical_failure_probability_claimed':False}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    if not args.verus:
        p.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='source-record-integrity-') as temp:
        work=Path(temp)
        result=assemble(work/'binding',qualify(args.verus.resolve(),work/'verify'))
    data=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.check and data!=(HERE/'evidence.json').read_text():
        raise ValueError('different record integrity result')
    print(data,end='')


if __name__=='__main__':
    main()
