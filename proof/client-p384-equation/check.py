#!/usr/bin/env python3
"""Join the selected ARM64 ES384 callback to the stock P-384 verification equation."""
import inspect
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for sibling in ('client-p384', 'client-p384-point-double'):
    sys.path.append(str(HERE.parent / sibling))
from dispatch import CLIENT, REV, N, P
from native_join import execute
from historical import run as historical
from kernel import main as kernel


def sha(b): return hashlib.sha256(b).hexdigest()


def main(args):
    pins = json.loads((HERE / 'parents.json').read_text())

    def parent(key, name='evidence.json'):
        p = f'proof/{key}/{name}'
        if p not in pins:
            raise ValueError('absent proof parent ' + p)
        return json.loads((ROOT / p).read_bytes())
    for p, h in pins.items():
        if sha((ROOT / p).read_bytes()) != h:
            raise ValueError('changed proof parent ' + p)
        x = json.loads((ROOT / p).read_bytes())
        identity = x.get('client_sha256', x.get('pinned_linux_arm64_sha256', x.get('elf_sha256')))
        if identity is not None and identity != CLIENT:
            raise ValueError('different client image ' + p)
    imp = parent('client-p384-import')
    order = parent('client-p384-order')
    product = parent('client-p384-products')
    wide = parent('client-p384-wide-remainder')
    multiply = parent('client-p384-point-mul')
    batch = parent('client-p384-batch-affine')
    blind = parent('client-p384-point-blind')
    affine = parent('client-p384-affine')
    verdict = parent('client-p384-verdict')
    if (imp['digest_import_call'] != order['callback']['import_call'] or order['callback']['input_bytes'] != 48 or
            int(order['selected_order_hex'], 16) != N or imp['signature_import_calls'] != ['0x38f6a4', '0x38f6e4']):
        raise ValueError('different scalar or digest reading')
    if (product['callback_modular_product_calls'] != list(map(multiply['callback'].get, ('u1_product_call', 'u2_product_call'))) or
        int(wide['public_input_limit_exclusive']) < 2**768 or
            [(r['point'], r['scalar']) for r in multiply['recoding_rows']] != [('public Q', 'u2'), ('generator G', 'u1')]):
        raise ValueError('different scalar arithmetic or row order')
    if (batch['caller']['call'] != '0x3c9880' or 'LINKED_BATCH_ALL_RECIPROCALS' not in batch['hol']['closed'] or
        blind['wnaf_blinding_call'] != '0x3c9998' or blind['completed_field_calls'] != ['BN_to_montgomery'] + ['BN_mod_mul_montgomery'] * 5 or
        blind['classified_returns']['done'] != {'field_entries_reached': 6, 'point_flag': 'cleared', 'return': 1} or
        any(blind['classified_returns'][f'field-{i}']['return'] != 1 for i in range(6)) or
            blind['field_helper_failure_postcondition'] != 'saved successful draw status; affected coordinate value unspecified'):
        raise ValueError('different point normalization or blinding outcome')
    if (multiply['callback']['affine_x_call'] != '0x3cbca0' or int(affine['arithmetic']['field_prime_hex'], 16) != P or
        'P384_PROJECTIVE_X' not in affine['arithmetic']['closed_theorems'] or
        any(v['one']['end'] != '0x3831b0' or v['other_nonnegative']['end'] != '0x383440' or
            v['negative']['end'] != '0x383440' for v in verdict['cases_by_point_length'].values())):
        raise ValueError('different affine coordinate or client status decision')
    native, article = execute(args.elf)
    rows, archived = historical(ROOT, parent('client-certificate-links')['archive'])
    theorems = kernel(args, article)
    sources = [*HERE.glob('*.py'), *HERE.glob('*.ml'), HERE / 'parents.json', *archived,
               HERE.parent / 'client-p384/equation.py', HERE.parent /
               'client-p384/scalars.py', HERE.parent / 'client-p384/dispatch.py',
               HERE.parent / 'client-certificate-links/observe.py', HERE.parent / 'client-cose-signature/replay.py',
               HERE.parent / 'client-sha384/check_adapter_vectors.py', HERE.parent / 'client-p384-point-mul/horner.ml',
               HERE.parent / 'client-p384-inverse/inverse.ml', HERE.parent / 'client-p384-point-double/algebra.py']
    return dict(schema=1, client_sha256=CLIENT, source_revision=REV, parents_sha256=pins,
                callback=native, verdict={
                    'test': verdict['signature_test'], 'advance': '0x3831b0', 'reject': '0x383440'},
                historical_equations=rows, hol=theorems, required_completed_blinding=blind['completed_field_calls'],
                source_digest_bytes=order['callback']['input_bytes'], signature_component_bytes=48,
                sources_sha256={str(p.resolve().relative_to(ROOT)): sha(p.read_bytes()) for p in sources})


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('elf', type=Path)
    p.add_argument('--hol', type=Path, default=os.environ.get('HOLLIGHT_DIR'),
                   required='HOLLIGHT_DIR' not in os.environ)
    p.add_argument('--hol-fifo', type=Path)
    p.add_argument('--hol-include', type=Path, action='append', default=[])
    p.add_argument('--hol-shared', type=Path)
    print(json.dumps(main(p.parse_args()), sort_keys=True, indent=2))
