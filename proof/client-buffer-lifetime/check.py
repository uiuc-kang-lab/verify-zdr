"""Replay trusted-client source-level buffer ownership and normal cleanup."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import fixture


HERE = Path(__file__).resolve().parent
PARENTS = {
    'proof/native-request-queue/evidence.json': 'da2536727c08e199ac5e812dcbe6543acc1bfa1350d251f25a7dac19f65839f2',
    'proof/forwarded-offer-receipt/evidence.json': '9e0d0e41342e6fe3bfa5d2d53665ca678f991b48cf99a4a93846635b2cd326fb',
    'proof/request-header-source-view/evidence.json': 'fbe5402a6265f6ba5ff85c38948200c71a322c1d0702522ab4cc0a3be0c7e0ce',
}
SOURCES = ('tee/nitro/src/bin/client.rs', 'tee/nitro/src/protocol.rs', 'tee/nitro/src/config.rs',
           'tee/src/channel.rs', 'tee/src/memory.rs', 'tee/boundary/src/effects.rs',
           'tee/boundary/src/records.rs', 'tee/Cargo.lock')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=HERE.parents[1])
    parser.add_argument('--verus', default=os.environ.get('ZDR_VERUS', 'verus'))
    parser.add_argument('--zeroize-crate', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    root = args.root.resolve()
    receipts = []
    source_pins = {path: digest(root/path) for path in SOURCES}
    for path, pin in PARENTS.items():
        fixture.check(digest(root/path) == pin, 'published parent changed: ' + path)
        record = json.loads((root/path).read_bytes())
        for source in source_pins.keys() & record['inputs_sha256'].keys():
            fixture.check(source_pins[source] == record['inputs_sha256'][source], 'published source changed: ' + source)
        receipts.append(record)
    queue, receipt, header = receipts
    fixture.check(queue['reference_request_limits'] == {'original': 16392, 'framed': 16392}, 'selected request limit changed')
    fixture.check(queue['images'] == receipt['images'], 'selected reference images disagree')
    compiler = Path(subprocess.check_output(['rustc', '--print', 'sysroot'], text=True).strip())/'bin/rustc'
    fixture.check(digest(compiler) == header['rustc_sha256'], 'selected rustc changed')
    verus = Path(shutil.which(args.verus) or args.verus).resolve()
    pins = {name: digest(verus.parent/name) for name in queue['strict_tools_sha256']}
    fixture.check(pins == queue['strict_tools_sha256'] == receipt['tools_sha256'] == header['tools_sha256'],
                  'selected verifier changed')
    config = (root/'tee/nitro/src/config.rs').read_text()
    for fragment in ('MAX_INPUT: usize = 16 * 1024;', 'MAX_OUTPUT: usize = 60 * 1024;',
                     'MAX_NEW_TOKENS: usize = 256;', 'max_request_bytes: (MAX_INPUT + 8) as u32,',
                     'max_response_bytes: MAX_OUTPUT as u32,'):
        fixture.check(fragment in config, 'selected reference size changed')
    effects = (root/'tee/boundary/src/effects.rs').read_text()
    fixture.check('Ok((code,n))=>10<=n<=final(plaintext).len()' in effects and
                  'crate::records::response_valid(final(plaintext)@.take(n as int),id@,session.approval().max_response as usize)' in effects and
                  'code==final(plaintext)@[9]' in effects, 'production response contract changed')

    archive = args.zeroize_crate
    if archive is None:
        cache = Path(os.environ.get('CARGO_HOME', Path.home()/'.cargo'))/'registry/cache'
        archive = next(cache.glob('*/zeroize-1.8.2.crate'), None)
    if archive is None or not archive.is_file():
        parser.error('supply the Cargo.lock zeroize-1.8.2.crate via --zeroize-crate')
    with tempfile.TemporaryDirectory() as directory:
        measured = fixture.replay(root, archive.resolve(), compiler, verus, Path(directory))
    article_files = ('README.md', 'check.py', 'fixture.py', 'fixture.rs.in', 'owners.rs')
    source_pins.update({'proof/client-buffer-lifetime/'+name: digest(HERE/name) for name in article_files})
    data = {
        'schema': 'client-buffer-lifetime/v1', 'source_revision': 'cbe043e1a19e9527e973cfbf7290fd6372bd0ce2',
        'parents_sha256': PARENTS, 'images': queue['images'], 'tools_sha256': pins,
        'rustc_sha256': header['rustc_sha256'], 'inputs_sha256': source_pins, **measured,
        'maximum_declared_owner_bytes': 155693,
        'scope': {
            'logical_owners': ['read_prompt', 'encoded_request', 'request_record', 'response_workspace', 'returned_response'],
            'source_scenarios': 16, 'maximum_encoded_request': 16392, 'maximum_response_body': 61440,
            'credit_requires_returned_drop': True, 'response_move_preserves_due_bytes': True,
            'partial_clear_counts_completed_prefix_only': True, 'models_ordinary_returning_control_flow': True,
            'compiled_fixture_effects': 'public deterministic replacements for external I/O and session effects',
            'peak_is_actual_allocated_capacity': False, 'includes_other_copies': False,
            'cleanup_after_abrupt_stop': None, 'native_erase_refinement': None, 'platform_disposal': None,
        },
    }
    output = HERE/'evidence.json'
    if args.write:
        output.write_text(json.dumps(data, sort_keys=True, indent=2)+'\n')
    else:
        fixture.check(json.loads(output.read_bytes()) == data, 'replayed evidence differs')
    print(f"{measured['strict_obligations']} strict obligations, {len(measured['synthetic_owner_traces'])} public traces, "
          f"{measured['stopped_prefixes']} prefixes, {measured['pending_destructor_cuts']} during a destructor, "
          f"{measured['moved_result_cuts']} with the returned response owner, peak {data['maximum_declared_owner_bytes']}")


if __name__ == '__main__':
    main()
