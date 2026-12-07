#!/usr/bin/env python3
"""Compile real cache-view consumers and reject forbidden safe-Rust aliases.

Every negative fixture must fail with the intended borrow-checker diagnostic at
its marked line. Missing dependencies/APIs or unrelated errors do not pass.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'target/cache-borrows'

APIS = {
    'session': {
        'construct': 'Session::new(&mut cells)',
        'append': 'cache.append_record(&[7, 8]).unwrap();',
        'view': 'cache.initialized_range(0, 2).unwrap()',
        'more': 'cache.append(9).unwrap();',
    },
    'kv': {
        'construct': 'KvCache::new(&mut cells, 2).unwrap()',
        'append': 'cache.append(&[7, 8]).unwrap();',
        'view': 'cache.record(0).unwrap()',
        'more': 'cache.append(&[9, 10]).unwrap();',
    },
    'layered': {
        'construct': 'LayeredCache::new(&mut cells, 2, 2, 2).unwrap()',
        'append': 'cache.append(0, &[7, 8]).unwrap();',
        'view': 'cache.record(0, 0).unwrap()',
        'more': 'cache.append(1, &[9, 10]).unwrap();',
    },
}
IMPORTS = '''#![forbid(unsafe_code)]
#![allow(unused_imports)]
use confined_inference::{session::Session, cache::KvCache, layered_cache::LayeredCache};
'''


def setup(api: dict) -> str:
    return ('let mut cells = [0u32; 8];\n'
            'let mut cache = ' + api['construct'] + ';\n'
            'cache.begin();\n' + api['append'] + '\n')


def fixtures():
    for name, api in APIS.items():
        for action, code, operation in [
            ('immutable', 'E0594', 'view[0] = 99;'),
            ('begin', 'E0502', 'cache.begin();'),
            ('finish', 'E0502', 'cache.finish();'),
            ('append', 'E0502', api['more']),
            ('backing_reuse', 'E0499', 'cells.fill(0);'),
            ('drop', 'E0505', 'drop(cache);'),
        ]:
            body = (setup(api) + 'let view = ' + api['view'] + ';\n'
                    + operation + ' // ERROR HERE\n'
                    + 'assert_eq!(view[0], 7);\n')
            yield name + '_' + action, code, IMPORTS + 'fn main() {\n' + body + '}\n'
        body = ('let mut cells = [0u32; 8];\nlet view;\n{\n'
                'let mut cache = ' + api['construct'] + ';\ncache.begin();\n'
                + api['append'] + '\nview = ' + api['view'] + '; // ERROR HERE\n'
                '}\nassert_eq!(view[0], 7);\n')
        yield name + '_outlives_cache', 'E0597', IMPORTS + 'fn main() {\n' + body + '}\n'


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / 'report.json').unlink(missing_ok=True)
    env = os.environ.copy()
    env.update(CARGO_HOME=str(ROOT / '.tools/cargo'),
               RUSTUP_HOME=str(ROOT / '.tools/rustup'), RUSTUP_TOOLCHAIN='1.100.0')
    env['PATH'] = str(ROOT / '.tools/cargo/bin') + os.pathsep + env.get('PATH', '')
    build = subprocess.run(
        ['cargo', 'build', '--offline', '--locked', '--lib', '--message-format=json',
         '--target-dir', str(OUT / 'build')], cwd=ROOT, env=env,
        text=True, capture_output=True)
    (OUT / 'build.stdout.jsonl').write_text(build.stdout)
    (OUT / 'build.stderr.log').write_text(build.stderr)
    if build.returncode:
        raise SystemExit('Library build failed; see target/cache-borrows/build.stderr.log')
    library = None
    search_dirs = set()
    for line in build.stdout.splitlines():
        item = json.loads(line)
        if item.get('reason') != 'compiler-artifact':
            continue
        for name in item['filenames']:
            path = Path(name)
            search_dirs.add(path.parent)
            if item['target']['name'] == 'confined_inference' and path.suffix == '.rlib':
                library = path
    if library is None:
        raise SystemExit('Cargo did not identify the inference library artifact')
    # Cargo layout differs by Rust version; use artifact metadata rather than
    # guessing target/debug/deps or the package-specific artifact directories.
    command = ['rustc', '--edition=2021', '--error-format=json',
               '--extern', 'confined_inference=' + str(library)]
    for directory in sorted(search_dirs):
        command += ['-L', 'dependency=' + str(directory)]

    positive = IMPORTS + 'fn main() {\n'
    for api in APIS.values():
        positive += ('{\n' + setup(api) + 'let view = ' + api['view'] + ';\n'
                     'assert_eq!(view, &[7, 8]);\n' + api['more'] + '\n'
                     'cache.begin();\n' + api['append'] + '\n'
                     'assert_eq!(' + api['view'] + ', &[7, 8]);\n'
                     'cache.finish();\ndrop(cache);\n'
                     'assert_eq!(cells, [0; 8]);\ncells.fill(9);\n}\n')
    positive += '}\n'
    source = OUT / 'positive.rs'
    source.write_text(positive)
    binary = OUT / 'positive'
    control = subprocess.run(command + [str(source), '-o', str(binary)],
                             cwd=ROOT, env=env, text=True, capture_output=True)
    (OUT / 'positive.diagnostics.jsonl').write_text(control.stderr)
    if control.returncode:
        raise SystemExit('Positive control did not compile; see target/cache-borrows/positive.diagnostics.jsonl')
    subprocess.run([str(binary)], check=True, cwd=ROOT, env=env)

    reports = []
    for name, code, content in fixtures():
        source = OUT / (name + '.rs')
        source.write_text(content)
        marked = [i for i, line in enumerate(content.splitlines(), 1) if '// ERROR HERE' in line]
        if len(marked) != 1:
            raise RuntimeError('Fixture must mark exactly one error line: ' + name)
        result = subprocess.run(command + [str(source), '--emit=metadata',
                                 '-o', str(OUT / (name + '.rmeta'))],
                                cwd=ROOT, env=env, text=True, capture_output=True)
        (OUT / (name + '.diagnostics.jsonl')).write_text(result.stderr)
        diagnostics = [json.loads(line) for line in result.stderr.splitlines() if line.startswith('{')]
        errors = [item for item in diagnostics
                  if item.get('level') == 'error' and item.get('code')]
        relevant = any(item['code']['code'] == code and any(
            span.get('is_primary') and span['line_start'] <= marked[0] <= span['line_end']
            and Path(span['file_name']).name == source.name
            for span in item.get('spans', [])) for item in errors)
        if result.returncode == 0 or not relevant or any(item['code']['code'] != code for item in errors):
            raise SystemExit('Unexpected diagnostic for ' + name + '; see target/cache-borrows/'
                             + name + '.diagnostics.jsonl')
        reports.append({'case': name, 'expected_code': code, 'marked_line': marked[0],
                        'rejected_by_borrow_checker': True})
        print('Rejected as expected:', name, code, flush=True)
    report = {'passed': True, 'positive_control_compiled_and_ran': True,
              'rustc': subprocess.run(['rustc', '-Vv'], cwd=ROOT, env=env,
                                     check=True, text=True, capture_output=True).stdout.strip(),
              'cases': reports,
              'scope': 'Safe-Rust borrow/lifetime constraints for Session, KvCache and LayeredCache views; not an unsafe-code or erasure proof.'}
    (OUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print('PASS: positive control and', len(reports), 'relevant borrow-checker rejections.')


if __name__ == '__main__':
    main()
