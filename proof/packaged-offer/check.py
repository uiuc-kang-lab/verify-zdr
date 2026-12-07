"""Verify the executable raw policy decoder and its application approval wrapper."""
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
FIELDS = HERE.parent / 'offer-policy-fields'
WIRE = HERE.parent / 'release-policy-wire'
spec = importlib.util.spec_from_file_location('packaged_offer_field_checker', FIELDS / 'check.py')
fields = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fields)


def stage(work):
    entry = fields.stage(work)
    shutil.copyfile(WIRE / 'policy.rs', entry.with_name('release_policy_wire.rs'))
    shutil.copyfile(HERE / 'packaged.rs', entry.with_name('packaged_offer.rs'))
    with entry.open('a') as out:
        out.write('\ninclude!("release_policy_wire.rs");\npub mod packaged_offer;\n')
    return entry

BASE = HERE.parent / 'offer-qualification'
PARENTS = {
    WIRE / 'evidence.json': 'c07d0556d7cbd846553495a37791b434af2fcade61227e4cc9919d70a9bd6271',
    FIELDS / 'evidence.json': '5df4b4414da6669ec49db8a9b13a72fdb02f717591bd89f371645524648a721e',
    BASE / 'evidence.json': '8d21edd7bbd64b7c72d54af027a9ff6da094be3918e22310fccf7601f53c87bb',
}
CONTROLS = (
    ('slice_another_field', 'slices', 'tokenizer:slice_subrange(raw,242,306)', 'tokenizer:slice_subrange(raw,150,214)'),
    ('skip_complete_file_comparison', 'unpack', 'if !wire::recognizes(raw,&f)', 'if false'),
    ('reject_ordinary_policies', 'unpack', 'if raw.len()!=675', 'if raw.len()==675'),
    ('swap_policy_pcrs', 'unpack', 'tokenizer:d.deployment[2],pcrs:d.pcrs};',
     'tokenizer:d.deployment[2],pcrs:[d.pcrs[1],d.pcrs[0],d.pcrs[2]]};'),
    ('discard_authenticated_file_digest', 'signed_release',
     'receipt.policy_sha256==P::sha256(raw), receipt.policy_sha256==P::sha256(signed)',
     'receipt.policy_sha256==P::sha256(raw), true'),
    ('ignore_call_challenge', 'verify_raw', 'noise,raw_policy,challenge,raw_offer,&d.pcrs',
     'noise,raw_policy,[0u8;32],raw_offer,&d.pcrs'),
    ('approve_using_other_measurements', 'verify_raw', 'challenge,raw_offer,&d.pcrs,&d.deployment',
     'challenge,raw_offer,&[[1u8;48];3],&d.deployment'),
)
NATIVE_KEYS = ('packager_policy_matches_original_fields', 'historical_release_wrapper_rejected',
               'rejected_policy_variants', 'cli_rejections', 'historical_document_sha256', 'original_cose_signature',
               'certificate_path_at_unix_second', 'historical_service_rejection')


def selected_parents(verifier):
    records = {}
    for path, pin in PARENTS.items():
        if fields.sha(path) != pin:
            raise ValueError('different predecessor ' + path.name)
        record = json.loads(path.read_bytes())
        for name, digest in record['inputs_sha256'].items():
            if fields.sha(ROOT / name) != digest:
                raise ValueError('changed predecessor input ' + name)
        for name, digest in record['tools_sha256'].items():
            if fields.sha(verifier.parent / name) != digest:
                raise ValueError('different verification tool ' + name)
        records[path] = record
    return records


def verify(work, verifier):
    entry = stage(work)
    source = entry.with_name('packaged_offer.rs')
    args = [verifier, '--crate-name', 'confined_boundary', '--crate-type', 'lib', '--num-threads', '4',
            '--triggers-mode', 'silent', '--rlimit', '60']
    checks = fields.strict([*args, '--no-cheating', entry], work)
    original = source.read_text()
    rejected = {}
    for label, function, old, new in CONTROLS:
        source.write_text(fields.once(original, old, new))
        try:
            code, log = fields.capture([*args, '--verify-only-module', 'packaged_offer', '--verify-function',
                                        '*'+function, entry], work, ok=False)
        finally:
            source.write_text(original)
        errors = re.findall(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$', log, re.M)
        if (not code or not errors or 'packaged_offer.rs:' not in log or
                not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?', log, re.M) or
                re.search(r'error\[E|rlimit|time.?out|resource limit|internal error', log, re.I)):
            raise ValueError('expected semantic failure for '+label+'\n'+log)
        rejected[label] = sorted(set(errors))
    return {'strict_joined_boundary': checks, 'semantic_controls': rejected,
            'staged_modules_sha256': {p.name: fields.sha(p) for p in
                                      (entry, source, entry.with_name('release_policy_wire.rs'),
                                       entry.with_name('offer_policy_fields.rs'), entry.with_name('offer_qualification.rs'))}}


def report(verifier, formal, native):
    records = selected_parents(verifier)
    archived = records[BASE / 'evidence.json']['archived_aws']
    staged = formal['staged_modules_sha256']
    inherited = records[FIELDS / 'evidence.json']['staged_boundary_sha256']
    if (staged['offer_qualification.rs'] != inherited['offer_qualification.rs']
            or staged['offer_policy_fields.rs'] != inherited['offer_policy_fields.rs']
            or staged['release_policy_wire.rs'] != fields.sha(WIRE / 'policy.rs')
            or staged['packaged_offer.rs'] != fields.sha(HERE / 'packaged.rs')):
        raise ValueError('the joint proof selects different source modules')
    if (native['historical_document_sha256'] != archived['document_sha256']
            or native['certificate_path_at_unix_second'] != archived['verification_unix_seconds']
            or native['historical_service_rejection'] != archived['service_rejection_stage']
            or any(native[k] is not True for k in ('original_cose_signature','packager_policy_matches_original_fields',
                                                   'historical_release_wrapper_rejected'))):
        raise ValueError('different native policy decoder or historical attestation replay')
    inputs = (Path(__file__), HERE/'packaged.rs', HERE/'README.md', HERE/'build_helper.py', HERE/'main.rs',
              HERE/'native_regression.rs', FIELDS/'fields.rs', FIELDS/'check.py', WIRE/'policy.rs', BASE/'offer.rs',
              ROOT/'tee/release/packaged_policy.py', ROOT/'tee/nitro/deploy/package.py',
              ROOT/'tee/nitro/examples/verify-public-offer/approval.rs', ROOT/'tee/nitro/src/verify.rs',
              ROOT/'tee/nitro/src/config.rs', ROOT/'tee/nitro/aws-root.der', ROOT/'tee/Cargo.lock')
    return {**formal, 'schema': 1, 'parents_sha256': {str(p.relative_to(ROOT)): h for p,h in PARENTS.items()},
            'inputs_sha256': {str(p.relative_to(ROOT)): fields.sha(p) for p in inputs},
            'tools_sha256': records[BASE/'evidence.json']['tools_sha256'], 'policy_wire_bytes': 675,
            'native_host': {k:native[k] for k in NATIVE_KEYS}}


if __name__ == '__main__':
    import sys
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    args = parser.parse_args()
    if not args.verus:
        parser.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='packaged-approval-') as tmp:
        work = Path(tmp)
        verifier = args.verus.resolve()
        selected_parents(verifier)
        formal = verify(work,verifier)
        _, text = fields.capture([sys.executable, HERE/'build_helper.py', 'test'],work)
        print(json.dumps(report(verifier, formal, json.loads(text)), sort_keys=True, indent=2))
