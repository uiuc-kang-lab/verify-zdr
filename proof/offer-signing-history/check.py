#!/usr/bin/env python3
"""Replay the prefix signing-history theorem on the production offer proof."""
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
PARENTS = {
    'proof/offer-qualification/evidence.json': '8d21edd7bbd64b7c72d54af027a9ff6da094be3918e22310fccf7601f53c87bb',
    'proof/client-certificate-links/evidence.json': 'c417ed2135c56a46c00cf7192adf2206b1fe99bdbcbc5467f240b19ab9b6f1bc',
    'proof/client-cose-signature/evidence.json': '9ed63a91859f261ac2909dbab3416c07b6a71b2e91be935c2f87758296321b31',
    'proof/client-p384-encoded-equation/evidence.json': 'b2e0f51c6aa57c0217347d8877cf81a6fae75bb206ee50b1dced303bc78be125',
    'proof/client-sha384-rust-evp/evidence.json': '6ba52cd312298c064c3f1ae5b469f8c0ee9c31b3009ce02c78dd1a54eae86ec1',
}
MODULES = {
    'client_cose_signature': ROOT / 'proof/client-cose-signature/message.rs',
    'client_certificate_links': ROOT / 'proof/client-certificate-links/links.rs',
    'signed_certificate_subject': HERE / 'subject.rs',
    'offer_signing_history': HERE / 'history.rs',
}
CONTROLS = (
    ('future signing entry', 'ledger_prefix', '0<=j<cut && #[trigger] log[j].signer', '0<=j<log.len() && #[trigger] log[j].signer'),
    ('another signing key', 'ledger_prefix', '#[trigger] log[j].signer==id(c.key) && log[j].message==c.message',
     '#[trigger] log[j].signer!=id(c.key) && log[j].message==c.message'),
    ('unmonitored delegation suppressed', 'anchored_from', '|| (i+1<checks.len() && recorded(log,cut,id,checks[i])',
     '|| (i+1>checks.len() && recorded(log,cut,id,checks[i])'),
    ('collision witness suppressed', 'classify', 'same_digest::<K,P>(log,cut,id,checks[i],j) && log[j].message!=checks[i].message)\n}',
     'same_digest::<K,P>(log,cut,id,checks[i],j) && log[j].message==checks[i].message)\n}'),
    ('child verifies own certificate', 'approved_offer_origin', 'key:path::point_bytes(certs[i],ps[i])',
     'key:path::point_bytes(certs[i+1],ps[i+1])'),
    ('certificate delegates to a different key', 'approved_offer_origin', 'subject::subject_key(checks[i].message)==checks[i+1].key\n    &&&',
     'subject::subject_key(checks[i].message)==checks[i].key\n    &&&'),
    ('wrong signed domain', 'certificate_tag', 'path::tbs_bytes(bytes,profile)[0]==0x30u8', 'path::tbs_bytes(bytes,profile)[0]==0x84u8'),
)


def replay(verus, work):
    stager = ROOT / 'proof/offer-qualification/check.py'
    spec = importlib.util.spec_from_file_location('verified_offer', stager)
    offer = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(offer)
    for name, digest in PARENTS.items():
        if offer.sha(ROOT / name) != digest:
            raise ValueError('changed proof predecessor ' + name)
    prior = json.loads((ROOT / 'proof/offer-qualification/evidence.json').read_bytes())
    for name, digest in prior['tools_sha256'].items():
        if offer.sha(verus.parent / name) != digest:
            raise ValueError('different verifier ' + name)
    lib = offer.stage(work)
    for name, digest in prior['staged_boundary_sha256'].items():
        if offer.sha(lib.parent / name) != digest:
            raise ValueError('different staged boundary ' + name)
    for name, source in MODULES.items():
        shutil.copyfile(source, lib.with_name(name + '.rs'))
        with lib.open('a') as stream:
            stream.write(f'\npub mod {name};\n')
    args = [verus, '--crate-type', 'lib', '--num-threads', '4', '--rlimit', '60', '--triggers-mode', 'silent']
    count = offer.strict([*args, '--no-cheating', lib], work)
    article = lib.with_name('offer_signing_history.rs')
    original = article.read_text()
    results = {}
    for name, function, old, new in CONTROLS:
        article.write_text(offer.once(original, old, new))
        try:
            status, report = offer.capture([*args, '--verify-only-module', 'offer_signing_history',
                                            '--verify-function', '*' + function, lib], work, ok=False)
        finally:
            article.write_text(original)
        if (not status or not re.search(r'^error: (assertion failed|postcondition not satisfied)', report, re.M)
                or 'offer_signing_history.rs:' not in report or re.search(r'timeout|timed out|rlimit|error\[E', report, re.I)):
            raise ValueError('unexpected semantic control result for ' + name + '\n' + report)
        results[name] = function
    native = json.loads((ROOT / 'proof/client-p384-encoded-equation/evidence.json').read_bytes())
    links = json.loads((ROOT / 'proof/client-certificate-links/evidence.json').read_bytes())
    hash_path = json.loads((ROOT / 'proof/client-sha384-rust-evp/evidence.json').read_bytes())
    if not (native['client_sha256'] == links['client_sha256'] == hash_path['elf_sha256']
            and 'RAW_ES384_ACCEPTS_IFF' in native['closed']):
        raise ValueError('different native interface')
    sources = [Path(__file__), stager, *MODULES.values()]
    return {'schema': 1, 'theorem': 'approved_offer_origin', 'from_issuance': 'path_from_issuance',
            'derived_subject_key': 'signed_subject', 'strict_verus_obligations': count,
            'parents_sha256': PARENTS, 'tools_sha256': prior['tools_sha256'],
            'inputs_sha256': {str(p.relative_to(ROOT)): offer.sha(p) for p in sources},
            'semantic_controls': results, 'client_sha256': native['client_sha256'],
            'native_conditional_interface': 'RAW_ES384_ACCEPTS_IFF', 'root_sha256': links['archive']['root_sha256'],
            'signature_checks_including_cose': [2, 17], 'certificate_and_cose_initial_octets': [48, 132],
            'issuer_log_before_decision_required': True, 'monitored_key_provisioning_required': True,
            'establishes_cryptographic_advantage': False}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    args = parser.parse_args()
    if args.verus is None:
        parser.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='offer-signing-history-') as directory:
        print(json.dumps(replay(args.verus.resolve(), Path(directory)), indent=2, sort_keys=True))
