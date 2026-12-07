#!/usr/bin/env python3
"""Verify the signing-game and measured-epoch alternatives for a client approval."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CALLER = ROOT / 'proof/client-approval-query-origin'
STAGER = ROOT / 'proof/offer-qualification/check.py'
PARENTS = {
    'proof/client-approval-query-origin/evidence.json': 'b0d17074a17f713dfdb5c179b3fab44c72704dc53e1090925c61940c1c8e61e5',
    'proof/offer-signing-reduction/evidence.json': '08108b83dfca01596da2e7d672fc4d69be42e830fa69dad3ad3044f18f371f0a',
}
CONTROLS = (
    ('allow an epoch enrolled after signing', 'later_epoch',
     'signed::provisioned::<A,N>(note,epochs(rows,signing+1))', 'signed::provisioned::<A,N>(note,epochs(rows,rows.len() as int))'),
    ('use a different signed preimage', 'prior_epoch', 'note.input==c.message', 'note.input!=c.message'),
    ('lose the signing provenance alternative', 'owner_from_source', '||| unbacked::<K,A,N>(rows,id,reached.last(),pos.last())',
     '||| false && unbacked::<K,A,N>(rows,id,reached.last(),pos.last())'),
    ('skip an unmonitored delegated subject', 'owner_from_source', '||| exists|i:int| #[trigger] reg::enrollment_gap',
     '||| false && exists|i:int| #[trigger] reg::enrollment_gap'),
    ('discard the global registry event', 'owner_from_source', '||| reg::run(p,id,es).missing', '||| false && reg::run(p,id,es).missing'),
    ('move the decision before its last verification', 'before_decision', '0<=pos.last()<decision<=rows.len(),\n    ensures reg::embedded',
     '0<=pos.last()<=decision<=rows.len(),\n    ensures reg::embedded'),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(work):
    caller = runpy.run_path(str(CALLER / 'check.py'))
    lib = caller['stage'](work)
    shutil.copyfile(HERE / 'from_checks.rs', lib.with_name('report_trace.rs'))
    with lib.with_name('signing_registry.rs').open('a') as stream:
        stream.write('\n#[path="report_trace.rs"] pub mod report_trace;\n')
    shutil.copyfile(HERE / 'owner.rs', lib.with_name('receipt_owner_signing.rs'))
    with lib.open('a') as stream:
        stream.write('\npub mod receipt_owner_signing;\n')
    return lib


def verify(verus, work):
    lib = stage(work)
    offer = runpy.run_path(str(STAGER))
    for name, digest in json.loads((STAGER.parent / 'evidence.json').read_bytes())['tools_sha256'].items():
        if sha(verus.parent / name) != digest:
            raise ValueError('different verification tool ' + name)
    args = [verus, '--crate-type', 'lib', '--num-threads', '1', '--triggers-mode', 'silent', '--rlimit', '60']
    count = offer['strict']([*args, '--no-cheating', lib], work)
    article = lib.with_name('receipt_owner_signing.rs')
    original = article.read_text()
    results = {}
    for name, fn, old, new in CONTROLS:
        article.write_text(offer['once'](original, old, new))
        try:
            rc, log = offer['capture']([*args, '--verify-only-module', 'receipt_owner_signing', '--verify-function',
                                        '*' + fn, lib], work, ok=False)
        finally:
            article.write_text(original)
        if (not rc or not re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)', log, re.M)
                or 'receipt_owner_signing.rs:' not in log
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?', log, re.M)
                or re.search(r'timed out|timeout|rlimit|resource limit|error\[E', log, re.I)):
            raise ValueError('unexpected semantic control result for ' + name + '\n' + log)
        results[name] = fn
    return count, results


def replay(verus, work):
    for name, pin in PARENTS.items():
        if sha(ROOT / name) != pin:
            raise ValueError('different proof predecessor ' + name)
        raw = json.loads((ROOT / name).read_bytes())
        for source, value in raw['inputs_sha256'].items():
            if sha(ROOT / source) != value:
                raise ValueError('changed predecessor input ' + source)
    count, controls = verify(verus, work)
    sources = [Path(__file__), HERE / 'owner.rs', HERE / 'from_checks.rs', STAGER, CALLER / 'check.py', CALLER / 'origin.rs',
               ROOT / 'proof/offer-signing-reduction/registry.rs', ROOT / 'proof/offer-verifier-queries/queries.rs',
               *[ROOT / 'tee/boundary/src' / f for f in ('signed_origin.rs','signed_fields.rs','receipt_gate.rs')]]
    return {'schema': 1, 'parents_sha256': PARENTS, 'inputs_sha256': {str(p.relative_to(ROOT)): sha(p) for p in sources},
            'strict_verus_obligations': count, 'semantic_controls': controls,
            'approval_theorem': 'owner_from_approval', 'ownership_event': 'receipt_gate::good_owner',
            'run_wide_registry_event': 'event(missing_signed_input) ==> false',
            'receipt_cut_and_whole_execution': True, 'epoch_must_precede_signing': True,
            'requires_faithful_enrollment_epochs_signing_and_query_order': True}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    args = cli.parse_args()
    if args.verus is None:
        cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='receipt-owner-signing-') as tmp:
        print(json.dumps(replay(args.verus.resolve(), Path(tmp)), indent=2, sort_keys=True))
