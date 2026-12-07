#!/usr/bin/env python3
"""Check both public-key forms against the stock P-384 mathematical group."""
import inspect  # Keep the standard module ahead of the project's ELF tool of the same name.
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for dependency in ('client-p384', 'client-p384-equation', 'client-p384-point-double', 'client-certificate-links'):
    sys.path.append(str(HERE.parent / dependency))
from dispatch import B, CLIENT, NID, P, PARAMS, REV, selected, static_bindings
from examples import run as examples
from replay import run as kernel

PARENTS = {
    'proof/client-p384/evidence.json': '5e80a11baabbb056bf52e6f70b2847af2efee412ff97b9c0c387655a2b86228b',
    'proof/client-p384-caller-width/evidence.json': '1c393709f1658a0084bc92f29ce3fea8610a0a3485ce0d1f134edcfac0903908',
    'proof/client-p384-verdict/evidence.json': '7745a0914976ed1114d6b18e00a9ed658024f9889ee3083ce2fa95a25065de9d',
    'proof/client-p384-equation/evidence.json': 'b45e4e97b2b03bdcd22dd6a5e9716c85a53c76ef325f634a3a4af0f97d382f6a',
    'proof/client-certificate-links/evidence.json': 'c417ed2135c56a46c00cf7192adf2206b1fe99bdbcbc5467f240b19ab9b6f1bc',
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(args):
    reports = {}
    for path, digest in PARENTS.items():
        data = (ROOT / path).read_bytes()
        row = json.loads(data)
        if sha(data) != digest or row['client_sha256'] != CLIENT:
            raise ValueError('different proof parent ' + path)
        reports[path] = row
    elf, _, symbols = selected(args.elf)
    static_bindings(elf, symbols)
    equation = reports['proof/client-p384-equation/evidence.json']['hol']
    if equation['stock_group'] != 'p384_group' or 'ECDSA_SELECTED_P384' not in equation['closed']:
        raise ValueError('different ECDSA public-point specification')
    verdict = reports['proof/client-p384-verdict/evidence.json']
    if sorted(map(int, verdict['cases_by_point_length'])) != [49, 97]:
        raise ValueError('different public point widths')
    params = (args.hol / 'EC/nistp384.ml').read_text()
    if f'p_384 = {P}`' not in params or f'b_384 = 0x{B:x}`' not in params:
        raise ValueError('selected curve record differs from mathematical coefficients')
    archived = reports['proof/client-certificate-links/evidence.json']['archive']
    public, fixtures = examples(ROOT, archived)
    proof = kernel(args)
    sources = [
        *sorted(HERE.glob('*.py')), *sorted(HERE.glob('*.ml')), *fixtures,
        ROOT / 'experiments/arm64-client/profiles.json', HERE.parent / 'client-p384/dispatch.py',
        HERE.parent / 'client-p384-equation/equation.ml', HERE.parent / 'client-p384-equation/kernel.py',
        HERE.parent / 'client-p384-point-double/algebra.py', HERE.parent / 'client-certificate-links/observe.py',
        ROOT / 'tee/boundary/src/p384_signature.rs',
    ]
    return dict(schema=1, client_sha256=CLIENT, source_revision=REV, selected_curve_record=hex(PARAMS),
                named_curve=NID, field_prime_hex=format(P, 'x'), curve_b_hex=format(B, 'x'),
                sqrt_exponent_hex=format((P+1)//4, 'x'), compressed_tags=[2, 3], uncompressed_tag=4,
                coordinate_bytes=48, form_lengths=[49, 97], hol=proof, public=public, parents_sha256=PARENTS,
                sources_sha256={str(p.resolve().relative_to(ROOT)): sha(p.read_bytes()) for p in sources})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    parser.add_argument('--hol', type=Path, default=os.environ.get('HOLLIGHT_DIR'), required='HOLLIGHT_DIR' not in os.environ)
    parser.add_argument('--hol-fifo', type=Path)
    parser.add_argument('--hol-include', type=Path, action='append', default=[])
    parser.add_argument('--hol-shared', type=Path)
    print(json.dumps(check(parser.parse_args()), sort_keys=True, indent=2))
