"""Reconstruct and authenticate the frozen #354 crate before adding the caller."""
import json
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = ROOT / 'proof/offer-verifier-queries'
OVERLAYS = runpy.run_path(str(HERE/'overlays.py'))

PREDECESSOR = '9d3fcedc295a56ba2e5d2d1cee3207a3bdd574ea67080352af2d5770357582b1'


def stage(work):
    qualification = runpy.run_path(str(ROOT/'proof/offer-qualification/check.py'))
    history = runpy.run_path(str(ROOT/'proof/offer-signing-history/check.py'))
    sha = qualification['sha']
    if sha(BASE/'evidence.json') != PREDECESSOR:
        raise ValueError('different verifier-query parent')
    prior = json.loads((BASE/'evidence.json').read_bytes())
    for path, expected in (prior['inputs_sha256'] | prior['parents_sha256']).items():
        if sha(ROOT/path) != expected:
            raise ValueError('different parent input ' + path)
    lib = qualification['stage'](work)
    base = json.loads((ROOT/'proof/offer-qualification/evidence.json').read_bytes())
    for name, digest in base['staged_boundary_sha256'].items():
        if sha(lib.parent/name) != digest:
            raise ValueError('different base module ' + name)
    modules = {**history['MODULES'], 'signing_registry': ROOT/'proof/offer-signing-reduction/registry.rs',
        'offer_query_budget': ROOT/'proof/offer-verifier-budget/budget.rs',
        'offer_verifier_queries': BASE/'queries.rs', 'verifier_query_bounds': BASE/'bounds.rs'}
    for name, file in modules.items():
        shutil.copyfile(file,lib.with_name(name+'.rs'))
        with lib.open('a') as stream:
            stream.write(f'\npub mod {name};\n')
    for name, file in [('p384_signature','scalars.rs'),('attestation_path','path.rs'),('attestation_acceptance','acceptance.rs')]:
        with lib.with_name(name+'.rs').open('a') as stream:
            stream.write('\n'+(BASE/file).read_text())
    for name, digest in prior['staged_modules_sha256'].items():
        if sha(lib.with_name(name+'.rs')) != digest:
            raise ValueError('different #354 Verus module '+name)
    originals = {name:lib.with_name(name+'.rs').read_text() for name in
        ['attestation_acceptance','attestation_path','nitro_client','client','offer_qualification']}
    OVERLAYS['apply'](lib)
    shutil.copyfile(HERE/'origin.rs',lib.with_name('client_approval_query_origin.rs'))
    with lib.open('a') as stream:
        stream.write('\npub mod client_approval_query_origin;\n')
    return lib, originals
