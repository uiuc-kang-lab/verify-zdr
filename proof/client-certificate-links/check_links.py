#!/usr/bin/env python3
"""Verify the links from the embedded trust root to the COSE signing leaf in the pinned client."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

from machine import CertificateLink, ENTRY, HASH, SIGNATURE, symbolic
from observe import observe
from request_execution import Counterexample

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COSE = ROOT / 'proof/client-cose-signature'
PINS = {
    'proof/client-cose-signature/evidence.json': '9ed63a91859f261ac2909dbab3416c07b6a71b2e91be935c2f87758296321b31',
    'proof/client-p384-verdict/evidence.json': '7745a0914976ed1114d6b18e00a9ed658024f9889ee3083ce2fa95a25065de9d',
    'proof/client-p384-caller-width/evidence.json': '1c393709f1658a0084bc92f29ce3fea8610a0a3485ce0d1f134edcfac0903908',
}
CLIENT = '4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def source(work, verus, prior):
    original = ROOT / 'proof/offer-qualification/check.py'
    if sha(original.read_bytes()) != prior['inputs_sha256'][str(original.relative_to(ROOT))]:
        raise ValueError('different certificate path proof staging code')
    parent = module('original_offer', original)
    lib = parent.stage(work)
    staged = json.loads((ROOT / 'proof/offer-qualification/evidence.json').read_bytes())
    for path, digest in staged['staged_boundary_sha256'].items():
        if sha((lib.parent / path).read_bytes()) != digest:
            raise ValueError('staged source mismatch: ' + path)
    for path, name in [(COSE / 'message.rs', 'client_cose_signature'), (HERE / 'links.rs', 'client_certificate_links')]:
        shutil.copyfile(path, lib.with_name(name + '.rs'))
        with lib.open('a') as stream:
            stream.write(f'\npub mod {name};\n')
    for name in ('verus', 'rust_verify', 'vstd.vir', 'z3'):
        if sha((verus.parent / name).read_bytes()) != prior['tools_sha256'][name]:
            raise ValueError('different source verification tool: ' + name)
    args = [verus, '--num-threads', '1', '--rlimit', '60', '--triggers-mode', 'silent',
            '--crate-type', 'lib', '--crate-name', 'confined_boundary']
    count = parent.strict([*args, '--no-cheating', lib], work)
    article = lib.with_name('client_certificate_links.rs')
    actual = article.read_text()
    negatives = {}
    for name, fn, old, new in (
        ('parent key replaced with child key', 'certified_edges', 'path::point_bytes(certs[i],profiles[i])',
         'path::point_bytes(certs[i+1],profiles[i+1])'),
        ('parent TBS in place of child TBS', 'certified_edges', 'path::tbs_bytes(certs[i+1],profiles[i+1])',
         'path::tbs_bytes(certs[i],profiles[i])'),
        ('unequal initial octets allowed', 'comparison', 'a[i]==b[i] && compares', 'a[i]!=b[i] && compares'),
    ):
        article.write_text(parent.once(actual, old, new))
        try:
            status, output = parent.capture([*args, '--verify-only-module', 'client_certificate_links',
                                             '--verify-function', '*' + fn, lib], work, ok=False)
        finally:
            article.write_text(actual)
        if (not status or not re.search(r'^error: (assertion failed|postcondition not satisfied)', output, re.M)
                or 'client_certificate_links.rs:' not in output or re.search(r'rlimit|timeout|timed out|error\[E', output, re.I)):
            raise ValueError(f'unexpected Verus diagnostic for {name}: {output}')
        negatives[name] = 'semantic obligation rejected'
    return count, negatives


def controls(image):
    results = {}
    for field, change, obligation in [('key', 'child', 'P-384 argument'), ('sign', 'move', 'scalar pointer'),
                                      ('tbs', 'parent', 'child TBS hash argument'), ('tbs_len', 'move', 'child TBS hash argument')]:
        link = CertificateLink(image, 'empty', 'absent', 'accepted')
        initial = getattr(link, field)
        expected = initial + link.bv(1) if change == 'move' else link.der[int(change == 'child')]
        setattr(link, field, expected)
        try:
            link.verify()
        except Counterexample as err:
            if obligation not in str(err):
                raise
        else:
            raise ValueError('accepted false certificate handoff: ' + field)
        results[field] = obligation
    return results


def run(args):
    for path, digest in PINS.items():
        if sha((ROOT / path).read_bytes()) != digest:
            raise ValueError('different predecessor: ' + path)
    prior = json.loads((COSE / 'evidence.json').read_bytes())
    for name, h in prior['inputs_sha256'].items():
        if sha((ROOT / name).read_bytes()) != h:
            raise ValueError('certificate predecessor input differs: ' + name)
    parent_offer = 'proof/offer-qualification/evidence.json'
    if sha((ROOT/parent_offer).read_bytes()) != prior['parents_sha256'][parent_offer]:
        raise ValueError('different staged offer witness')
    data = args.client.read_bytes()
    if sha(data) != CLIENT or prior['pinned_linux_arm64_sha256'] != CLIENT:
        raise ValueError('different client image')
    sys.path.insert(0, str(ROOT / 'proof/native-wipe'))
    elf = module('link_elf', ROOT / 'proof/native-wipe/elf.py')
    names, _ = elf.machine.symbols(data)
    selected = {}
    for pc, symbol in [(ENTRY, '11verify_link'), (HASH, '7hash384'), (SIGNATURE, '16verify_signature')]:
        [row] = [s for s in names if s['address'] == pc and symbol in s['symbol']]
        selected[hex(pc)] = sha(elf._linked_data(data, pc, row['size'], 5))
    with tempfile.TemporaryDirectory(prefix='client-certificate-links-') as temp:
        work = Path(temp)
        engine = work / 'source'
        engine.mkdir()
        count, source_controls = source(engine, args.verus.resolve(), prior)
        native = symbolic(data)
        checked = controls(data)
        archived = observe(args.client.resolve(), work / 'public', args.clang, args.lld, args.qemu)
    files = [HERE / f for f in ('check_links.py','machine.py','observe.py','links.rs')]
    files += [ROOT / 'proof/nsm-issuer' / f for f in ('request_execution.py','response_loops.py','wire_vectors.py','request-requirements.txt')]
    files += [ROOT / parent_offer, COSE / 'message.rs', COSE / 'replay.py', ROOT / 'tee/boundary/src/attestation_path.rs']
    return {'client_sha256': CLIENT, 'parents_sha256': PINS, 'strict_verus_obligations': count,
            'source_controls': source_controls, 'machine_controls': checked, 'symbolic': native, 'archive': archived,
            'linked_code_sha256': selected, 'inputs_sha256': {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in files}}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('client', type=Path)
    cli.add_argument('--verus', type=Path, default=os.getenv('ZDR_VERUS'))
    for name in ('clang', 'lld', 'qemu'):
        cli.add_argument('--' + name, required=True)
    args = cli.parse_args()
    if args.verus is None:
        cli.error('source scripts/env.sh or supply --verus')
    print(json.dumps(run(args), indent=2, sort_keys=True))
