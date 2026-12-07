#!/usr/bin/env python3
"""Qualify four pinned Nitro CLI ARM64 boot inputs against the release reader."""
import argparse
import hashlib
import ast
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = 'proof/eif-measurement-stream/evidence.json'
REVISION = '536dca352e130e23bb39b6227753c91ad702048d'
BLOBS = {
    'Image': '5503018854dbc9ff4e3356d0912eb8d3256c6af6',
    'cmdline': '347d16b9720a63744e2018431250fbac2658721d',
    'init': '4825177283ee249df32fc07e129805380fe62a64',
    'nsm.ko': '1f3fd871816513430a5a5911ca729dded5bb5409',
}
READER = 'tee/release/eif_measurements.py'
ARCHIVE = 'tee/release/eif_payloads.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def record(data):
    return {'bytes': len(data), 'sha256': sha(data)}


def regular_assets(directory):
    assets = {}
    published = {}
    for name, expected in BLOBS.items():
        data = (directory / name).read_bytes()
        header = f'blob {len(data)}\0'.encode()
        require(hashlib.sha1(header + data).hexdigest() == expected, 'upstream Git blob differs: ' + name)
        published[name] = {**record(data), 'git_blob': expected}
        assets['kernel' if name == 'Image' else name] = data
    # Nitro CLI passes trim().to_string() to EifBuilder; CString::into_bytes()
    # excludes the terminator. The pinned input is ASCII and ends in one LF.
    cmd = assets['cmdline']
    require(cmd.isascii() and cmd.strip() + b'\n' == cmd and b'\0' not in cmd, 'command-line encoding')
    assets['cmdline'] = cmd.strip()
    return assets, published


def proofs(verus, work):
    original = (HERE / 'identity.rs').read_text()
    tests = {
        'ordinary': None,
        'allow_second_archive': ('&& row.first_archive &&', '&&'),
        'allow_duplicates': ('old == Some(None) &&', ''),
        'skip_digest_comparison': ('&& row.record==want', ''),
        'skip_execute_permission': ('(name!=Selected::Init || row.owner_execute)', 'true'),
    }
    results = {}
    for name, mutation in tests.items():
        src = original
        if mutation:
            before, after = mutation
            require(src.count(before) == 1, name)
            src = src.replace(before, after)
        path = work / 'identity.rs'
        path.write_text(src)
        args = [verus, '--crate-type', 'lib', '--crate-name', 'eif_bootstrap', '--num-threads', '1',
                '--triggers-mode', 'silent', '--no-cheating', '--out-dir', str(work), str(path)]
        p = subprocess.run(args, cwd=work, text=True, capture_output=True, timeout=120)
        log = p.stdout + p.stderr
        if mutation:
            location = re.search(r'error: postcondition not satisfied\s*--> [^\n]+?identity.rs:(\d+):', log)
            start = src[:src.index('proof fn invariant')].count('\n') + 1
            stop = src[:src.index('proof fn bootstrap_members')].count('\n') + 1
            require(location and start <= int(location[1]) < stop, log)
            require(p.returncode and 'error: postcondition not satisfied' in log and
                    'verification results::' in log and 'resource limit' not in log.lower() and 'timed out' not in log.lower(), log)
            results[name] = 'invariant rejected'
        else:
            matched = re.search(r'^verification results:: (\d+) verified, 0 errors$', log, re.M)
            require(p.returncode == 0 and matched and 'partial verification' not in log, log)
            results[name] = int(matched[1])
    return results


def reader_guards(root):
    """Check the admission/storage transitions used by the per-name invariant."""
    sys.path.insert(0, str(root / 'proof/eif-measurement-stream'))
    from reader import sequence

    src = ast.parse((root / ARCHIVE).read_text())
    sequence(src.body, "BOOT_FILES = ('init', 'nsm.ko')")
    fn, = [x for x in src.body if getattr(x, 'name', None) == 'check_ramdisk']
    loop, = [x for x in fn.body if isinstance(x, ast.While)]
    sequence(fn.body, """
        if index == 1:
            expected = {'rootfs/' + name: artifacts['image/' + name] for name in ARTIFACTS}
            expected['cmd'] = record(COMMAND)
            protected = set(expected) | {'env'}
        else:
            expected = {name: bootstrap_profile[name] for name in BOOT_FILES} if bootstrap_profile is not None else {}
            protected = set(expected)
        file_paths = protected | (set(BOOT_FILES) if bootstrap_profile is not None else set())
        files = {}
    """)
    sequence(loop.body, """
        if index and bootstrap_profile is not None and name in BOOT_FILES:
            raise ValueError('bootstrap file also appears in the customer ramdisk: ' + name)
        if ((index and name == 'rootfs' and not stat.S_ISDIR(mode))
                or any(name.startswith(path + '/') for path in file_paths)):
            raise ValueError('path conflicts with expected application layout')
        if stat.S_ISDIR(mode):
            if size or name in protected: raise ValueError('invalid newc directory')
            continue
        if not stat.S_ISREG(mode) or links != 1:
            raise ValueError('expected a single-link regular file or a directory')
        check = name in protected
        if check and name in files: raise ValueError('duplicate selected newc member: ' + name)
        if check and name in expected and size != expected[name]['bytes']:
            raise ValueError('embedded length differs: ' + name)
        digest = hashlib.sha256() if check else None
        for block in stream.blocks(size):
            if check: digest.update(block)
        check_padding(stream, -size % 4)
        if check:
            result = {'bytes': size, 'sha256': digest.hexdigest()}
            if name in expected and result != expected[name]:
                raise ValueError('embedded digest differs: ' + name)
            if name == 'init' and not mode & stat.S_IXUSR:
                raise ValueError('bootstrap init lacks owner execute permission')
            if name == 'rootfs/service' and not mode & stat.S_IXUSR:
                raise ValueError('embedded service lacks owner execute permission')
            files[name] = result
    """)
    sequence(fn.body, """
        if set(files) != protected:
            which = 'customer' if index else 'bootstrap'
            raise ValueError(which + ' ramdisk is missing selected files')
        return files
    """)


def replay(root, work, assets):
    sys.path.insert(0, str(root / 'tee/release'))
    sys.path.insert(0, str(root / 'proof/eif-measurement-stream'))
    import eif_measurements
    import eif_payloads
    import replay as layouts

    members = {name: name.encode() for name in eif_payloads.ARTIFACTS}
    artifacts = {'image/' + n: record(data) for n, data in members.items()}
    application = [('rootfs/' + n, data, 0o100755) for n, data in members.items()]
    application.extend([('cmd', b'/service\n', 0o100644), ('env', b'', 0o100644)])
    boot = [(n, assets[n], 0o100755) for n in ('init', 'nsm.ko')]
    expected = {n: record(data) for n, data in assets.items()}

    def read(boot_rows, app_rows, kernel=assets['kernel'], cmdline=assets['cmdline']):
        sections = [(1, kernel), (2, cmdline), (3, layouts.archive(boot_rows)), (3, layouts.archive(app_rows))]
        pcrs = {f'PCR{i}': hashlib.sha384(bytes(48) + hashlib.sha384(x).digest()).hexdigest()
                for i, x in enumerate(layouts.streams(sections))}
        raw = layouts.envelope(sections)
        path = work / 'candidate.eif'
        path.write_bytes(raw)
        return eif_measurements.verify(path, record(raw), pcrs, False,
                                       payload_artifacts=artifacts, bootstrap_profile=expected)

    report = read(boot, application)
    require(report['bootstrap_components'] == expected, 'boot assets differ')
    require(report['customer_ramdisk_files']['rootfs/service'] == artifacts['image/service'], 'service differs')
    cases = [
        ('missing module', boot[:1], application, {}, 'missing selected files'),
        ('non-executable init', [('init', assets['init'], 0o100644), boot[1]], application, {}, 'execute permission'),
        ('repeated init', boot + [('./init', assets['init'], 0o100755)], application, {}, 'duplicate selected'),
        ('second archive init', boot, application + [boot[0]], {}, 'also appears'),
        ('second archive module child', boot, application + [('nsm.ko/item', b'', 0o100644)], {}, 'conflicts'),
        ('different module', [boot[0], ('nsm.ko', bytes(len(assets['nsm.ko'])), 0o100755)], application, {}, 'digest differs'),
        ('changed kernel', boot, application, {'kernel': bytes(len(assets['kernel']))}, 'digest differs'),
        ('untrimmed command line', boot, application, {'cmdline': assets['cmdline'] + b'\n'}, 'length differs'),
    ]
    failures = []
    for label, boot_rows, app_rows, changed, why in cases:
        try:
            read(boot_rows, app_rows, **changed)
        except ValueError as err:
            require(why in str(err), f'{label}: {err}')
        else:
            raise ValueError('accepted changed fixture: ' + label)
        failures.append(label)
    return report['measurements'], failures


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('blobs', type=Path, help='aws-nitro-enclaves-cli blobs/aarch64 at the pinned revision')
    p.add_argument('--sources', type=Path, default=ROOT)
    p.add_argument('--check', action='store_true')
    args = p.parse_args()
    root = args.sources.resolve()
    reader_guards(root)
    assets, published = regular_assets(args.blobs)
    parent = json.loads((root / PARENT).read_bytes())
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    sources = {n: sha((root / n).read_bytes()) for n in (READER, ARCHIVE)}
    require(sources == parent['inputs_sha256'], 'different PCR reader')
    with tempfile.TemporaryDirectory() as tmp:
        checked = proofs(verus, Path(tmp))
        pcrs, failures = replay(root, Path(tmp), assets)
    result = {
        'schema': 'nitro-eif-bootstrap-identity-v1', 'upstream_commit': REVISION,
        'published_aarch64_blobs': published, 'components': {n: record(data) for n, data in assets.items()},
        'command_line': assets['cmdline'].decode('ascii'), 'parents_sha256': {PARENT: sha((root / PARENT).read_bytes())},
        'inputs_sha256': sources | {'proof/eif-measurement-stream/replay.py':
                                      sha((root / 'proof/eif-measurement-stream/replay.py').read_bytes())},
        'article_sha256': {n: sha((HERE / n).read_bytes()) for n in ('check.py', 'identity.rs')},
        'tools_sha256': {'verus': sha(verus.read_bytes()), 'z3': sha((verus.parent/'z3').read_bytes())},
        'formal_checks': checked, 'constructed_fixture_pcrs': pcrs, 'changed_fixtures_rejected': failures,
        'scope': {'normalized_archive_members': True, 'requires_signed_release_validation': True,
                  'deployed_image_selected': False, 'kernel_execution_observed': False},
    }
    output = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.check:
        require(output == (HERE / 'evidence.json').read_text(), 'receipt differs')
        print('Verified selected kernel, command line, init and NSM module')
    else:
        print(output, end='')


if __name__ == '__main__':
    main()
