#!/usr/bin/env python3
"""Verify the source dispatch observer, check its erasure, and reject semantic mutations."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import erasure

PARENTS = {
    'proof/offer-qualification/evidence.json': '8d21edd7bbd64b7c72d54af027a9ff6da094be3918e22310fccf7601f53c87bb',
    'proof/offer-signing-history/evidence.json': '513a411402c5d6242e2a76793fcc61e869f573dac3b78161b17e3e60778e6d95',
    'proof/offer-signing-reduction/evidence.json': '08108b83dfca01596da2e7d672fc4d69be42e830fa69dad3ad3044f18f371f0a',
    'proof/offer-verifier-budget/evidence.json': 'c3c96cee7ffb9c467198aa5d7c8441084f33d747fef61908754bb24611a44793',
}
CONTROLS = [
    ('discard a false primitive return', 'p384_signature', 'verify_observed',
     '*log=Ghost(log@.push(row));', 'if answer {*log=Ghost(log@.push(row));}'),
    ('charge a scalar-filter rejection', 'p384_signature', 'verify_observed',
     'final(log)@ == (if valid(signature@)', 'final(log)@ == (if true'),
    ('substitute the raw preimage at the hash', 'offer_verifier_queries', 'hash_input',
     '*raw=Ghost(bytes@);', '*raw=Ghost(Seq::empty());'),
    ('assign the COSE query to a certificate', 'attestation_acceptance', 'authenticate_signature_observed',
     'signature,raw,Ghost(true),log)', 'signature,raw,Ghost(false),log)'),
    ('bind certificate verification to the subject point', 'offer_verifier_queries', 'verify_link_observed',
     'key:path::point_bytes(parent,pp)', 'key:path::point_bytes(child,cp)'),
    ('invert the observed registry result', 'offer_verifier_queries', 'registry_step',
     't.missing || (row.answer &&', 't.missing || (!row.answer &&'),
    ('omit a possible final dispatch from the cost', 'verifier_query_bounds', 'interleaved_source_budget',
     'es.len()<=17*runs.len()', 'es.len()<=16*runs.len()'),
]


def semantic(args, lib, work, offer):
    results = {}
    for name, changed, function, old, new in CONTROLS:
        target = 'attestation_path' if function == 'verify_link_observed' else changed
        file = lib.with_name(changed + '.rs')
        original = file.read_text()
        try:
            file.write_text(offer['once'](original, old, new))
            status, report = offer['capture']([*args, '--verify-only-module', target,
                '--verify-function', '*' + function, lib], work, ok=False)
        finally:
            file.write_text(original)
        errors = sorted(set(re.findall(r'^error: (postcondition not satisfied|precondition not satisfied|assertion failed)$', report, re.M)))
        if (not status or not errors or target + '.rs:' not in report
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?', report, re.M)
                or re.search(r'timeout|timed out|rlimit|resource limit|error\[E', report, re.I)):
            raise ValueError('unexpected mutation result for ' + name + '\n' + report)
        results[name] = errors
    return results


def run(verus, work):
    stager = ROOT / 'proof/offer-qualification/check.py'
    history_stager = ROOT / 'proof/offer-signing-history/check.py'
    offer = runpy.run_path(str(stager))
    history = runpy.run_path(str(history_stager))
    sha = offer['sha']
    receipts = {}
    for name, expected in PARENTS.items():
        if sha(ROOT / name) != expected:
            raise ValueError('different parent receipt ' + name)
        receipts[name] = json.loads((ROOT / name).read_bytes())
    base = receipts['proof/offer-qualification/evidence.json']
    for name, digest in base['tools_sha256'].items():
        if sha(verus.parent / name) != digest:
            raise ValueError('different verifier ' + name)
    source = ROOT / 'tee/boundary/src'
    for name, expected in base['production_boundary_sha256'].items():
        if sha(source / name) != expected:
            raise ValueError('different production file ' + name)
    for name, receipt in receipts.items():
        if name != 'proof/offer-qualification/evidence.json':
            for file, expected in receipt['inputs_sha256'].items():
                if sha(ROOT / file) != expected:
                    raise ValueError('different proof input ' + file)

    erased = erasure.check(HERE, source)
    # Removing only the observing route preserves the erased executable program.
    # It must nevertheless be rejected at the source binding.
    route_target = erasure.body((HERE / 'path.rs').read_text(), 'verify_observed')
    bypass = offer['once'](route_target, 'verify_link_observed(p,chain[last]', 'verify_link(p,chain[last]')
    try:
        erasure.route(bypass, 'attestation_path', 'verify')
    except ValueError as error:
        if 'missing observed route' not in str(error):
            raise
    else:
        raise ValueError('the unobserved leaf link passed routing validation')
    lib = offer['stage'](work)
    for name, digest in base['staged_boundary_sha256'].items():
        if sha(lib.parent / name) != digest:
            raise ValueError('different base staging ' + name)
    modules = {**history['MODULES'],
        'signing_registry': ROOT / 'proof/offer-signing-reduction/registry.rs',
        'offer_query_budget': ROOT / 'proof/offer-verifier-budget/budget.rs',
        'offer_verifier_queries': HERE / 'queries.rs',
        'verifier_query_bounds': HERE / 'bounds.rs'}
    for name, article in modules.items():
        shutil.copyfile(article, lib.with_name(name + '.rs'))
        with lib.open('a') as stream:
            stream.write(f'\npub mod {name};\n')
    for name, (extra, _) in erasure.COPIES.items():
        target = lib.with_name(name + '.rs')
        if sha(target) != sha(source / (name + '.rs')):
            raise ValueError('the observed production module was rewritten during staging ' + name)
        with target.open('a') as stream:
            stream.write('\n' + (HERE / extra).read_text())

    args = [verus, '--crate-type', 'lib', '--num-threads', '4', '--rlimit', '60', '--triggers-mode', 'silent']
    count = offer['strict']([*args, '--no-cheating', lib], work)
    controls = semantic(args, lib, work, offer)
    files = [HERE / 'check.py', HERE / 'erasure.py', stager, history_stager, *modules.values(),
        *(HERE / extra for extra, _ in erasure.COPIES.values()),
        *(source / (name + '.rs') for name in erasure.COPIES)]
    return {
        'schema': 1, 'parents_sha256': PARENTS,
        'inputs_sha256': {str(file.relative_to(ROOT)): sha(file) for file in files},
        'staged_modules_sha256': {name: sha(lib.with_name(name + '.rs')) for name in [*modules, *erasure.COPIES, 'lib']},
        'tools_sha256': base['tools_sha256'], 'production_erasure_sha256': erased,
        'structural_control': 'rejected unobserved leaf link',
        'strict_verus_obligations': count, 'semantic_controls': controls,
        'client_sha256': receipts['proof/offer-signing-history/evidence.json']['client_sha256'],
        'source_entry': 'attestation_acceptance::verify_observed',
        'theorems': ['actual_rows', 'passed_before_last', 'prefix_cost', 'registry_step',
                     'successful_history', 'source_budget', 'interleaved_source_budget'],
        'max_certificate_calls': 16, 'max_cose_calls': 1, 'max_calls_per_attempt': 17,
        'max_certificate_message_bytes': 1024, 'max_cose_message_bytes': 16297,
        'max_raw_bytes_per_attempt': 32681,
        'covers_rejected_returns': True, 'counts_returned_primitive_calls': True,
        'requires_faithful_interleaving_of_returning_source_prefixes': True,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    args = parser.parse_args()
    if args.verus is None:
        parser.error('source scripts/env.sh or use --verus')
    with tempfile.TemporaryDirectory(prefix='offer-verifier-queries-') as tmp:
        print(json.dumps(run(args.verus.resolve(), Path(tmp)), indent=2, sort_keys=True))
