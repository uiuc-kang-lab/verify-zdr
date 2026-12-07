#!/usr/bin/env python3
"""Verify verifier-input sizes and the query budgets over interleaved invocations."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REDUCTION = ROOT / 'proof/offer-signing-reduction'
PARENT = '08108b83dfca01596da2e7d672fc4d69be42e830fa69dad3ad3044f18f371f0a'
CONTROLS = (
    ('undersize the COSE message', 'report_limit', '.len()<=16297,\n{\n    let l=e.layout@;', '.len()<=16296,\n{\n    let l=e.layout@;'),
    ('exclude the last report', 'query_budget', 'es.len()<=17*started', 'es.len()<=16*started'),
    ('omit a signed input byte', 'query_budget', 'volume(es)<=32681*started', 'volume(es)<=32680*started'),
    ('discard previous interleaved checks', 'partition', 'through(es,id,report)+per_attempt(es,id,report)', 'per_attempt(es,id,report)'),
)


def verify(verus, work):
    checkfile = REDUCTION / 'check.py'
    spec = importlib.util.spec_from_file_location('registry_proof', checkfile)
    prior = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(prior)
    stager = ROOT / 'proof/offer-qualification/check.py'
    offer = prior.module('offer', stager)
    path = REDUCTION / 'evidence.json'
    if offer.sha(path) != PARENT:
        raise ValueError('different offer-signing reduction')
    history = prior.module('history', prior.ORIGIN / 'check.py')
    origin = json.loads((prior.ORIGIN / 'evidence.json').read_bytes())
    for tool, expected in origin['tools_sha256'].items():
        if offer.sha(verus.parent / tool) != expected:
            raise ValueError('different verifier ' + tool)
    lib = offer.stage(work)
    staged = json.loads((ROOT / 'proof/offer-qualification/evidence.json').read_bytes())
    for name, digest in staged['staged_boundary_sha256'].items():
        if offer.sha(lib.parent / name) != digest:
            raise ValueError('different staged boundary ' + name)
    sources = {**history.MODULES, 'signing_registry': REDUCTION / 'registry.rs', 'offer_query_budget': HERE / 'budget.rs'}
    for name, source in sources.items():
        shutil.copyfile(source, lib.with_name(name + '.rs'))
        with lib.open('a') as stream:
            stream.write(f'\npub mod {name};\n')
    args = [verus, '--crate-type', 'lib', '--num-threads', '4', '--rlimit', '60', '--triggers-mode', 'silent']
    count = offer.strict([*args, '--no-cheating', lib], work)
    article = lib.with_name('offer_query_budget.rs')
    original = article.read_text()
    controls = {}
    for name, function, old, new in CONTROLS:
        article.write_text(offer.once(original, old, new))
        try:
            rc, log = offer.capture([*args, '--verify-only-module', 'offer_query_budget', '--verify-function',
                                     '*' + function, lib], work, ok=False)
        finally:
            article.write_text(original)
        if (not rc or not re.search(r'^error: (assertion failed|postcondition not satisfied)', log, re.M)
                or 'offer_query_budget.rs:' not in log or re.search(r'timed out|timeout|rlimit|error\[E', log, re.I)):
            raise ValueError('unexpected semantic control result for ' + name + '\n' + log)
        controls[name] = function
    inputs = [Path(__file__), stager, checkfile, *sources.values(), ROOT / 'tee/boundary/src/attestation_der.rs',
              ROOT / 'tee/boundary/src/attestation_parser.rs']
    return {'parents_sha256': {str(path.relative_to(ROOT)): PARENT},
            'inputs_sha256': {str(p.relative_to(ROOT)): offer.sha(p) for p in inputs},
            'strict_verus_obligations': count, 'semantic_controls': controls, 'client_sha256': origin['client_sha256'],
            'theorem': 'query_budget', 'maximum_checks_per_started_attempt': 17, 'maximum_signed_input_bytes_per_attempt': 32681,
            'maximum_certificate_input_bytes': 1024, 'maximum_cose_input_bytes': 16297, 'minimum_cose_envelope_overhead_bytes': 87,
            'max_certificate_and_report_checks': [16, 1], 'includes_inflight_and_rejected_attempts': True,
            'deployment_call_trace_and_costs_verified': False}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    args = cli.parse_args()
    if args.verus is None:
        cli.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='signing-input-budget-') as directory:
        print(json.dumps(verify(args.verus.resolve(), Path(directory)), indent=2, sort_keys=True))
