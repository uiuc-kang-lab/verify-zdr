"""Verify the work of reconstructing other channels in the interleaved tester."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RANK = HERE.parent / 'padded-rank-joint-law/check.py'
PREDECESSOR = HERE.parent / 'padded-interleaved-roster'
CONTROLS = [
    ('skip_the_response_suffix', 'scans', 'total', 'let final_scan=a+b+c;', 'let final_scan=a+b;'),
    ('drop_present_submissions', 'scans', 'witness', 'Some(msg) if ready', 'Some(msg) if false && ready'),
    ('charge_intercepted_operand', 'scans', 'original', 'cmd->Submit_2,(fuel-1) as nat),0)', 'cmd->Submit_2,(fuel-1) as nat),1)'),
    ('drop_second_handshake_seal', 'setup', 'prices', 'let (two,n)=flight', 'let (two,_)=flight'),
]


def stage(directory):
    previous = runpy.run_path(str(PREDECESSOR / 'check.py'))['stage'](directory)
    modules = [HERE / 'scans.rs', HERE / 'setup.rs']
    for path in modules:
        shutil.copyfile(path, directory / path.name)
    return previous + modules


def check(directory):
    rank = runpy.run_path(str(RANK))
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    toolchain = rank['tools_identity'](verus)
    sha = rank['sha']
    driver = rank['load']('boundary', rank['BOUNDARY_CHECK'])
    native = rank['load']('roster', rank['ROSTER_BUILD'])
    parent = PREDECESSOR / 'evidence.json'
    pins = json.loads(parent.read_bytes())['inputs_sha256']
    modules = stage(directory)
    for path in [parent, HERE / 'check.py', *modules]:
        name = str(path.relative_to(ROOT))
        digest = sha(path)
        if name in pins and pins[name] != digest:
            raise ValueError(f'changed predecessor: {name}')
        pins[name] = digest
    for name, expected in pins.items():
        if sha(ROOT / name) != expected:
            raise ValueError(f'changed qualified source: {name}')
    boundary, count = driver.boundary(directory, verus)
    roster, closure = native.exports(directory, boundary, verus)
    flags = rank['flags'](verus, boundary, roster)
    lib = directory / 'lib.rs'
    lib.write_text(''.join(f'pub mod {path.stem};\n' for path in modules))
    verified = driver.strict([*flags, '--no-cheating', '--compile', lib], directory)
    rejected = []
    for label, module, function, old, new in CONTROLS:
        target = directory / f'{module}.rs'
        original = target.read_text()
        if original.count(old) != 1:
            raise ValueError(f'changed control anchor: {label}')
        target.write_text(original.replace(old, new))
        try:
            code, output = driver.run([*flags, '--verify-only-module', module, '--verify-function', function, lib], directory)
        finally:
            target.write_text(original)
        error = re.search(r'^error: (postcondition not satisfied|assertion failed|precondition not satisfied)', output, re.M)
        if code != 1 or not error or re.search(r'^error\[E|resource limit|timed out|internal error', output, re.M | re.I):
            raise ValueError(f'{label}: {output[-4000:]}')
        rejected.append({'mutation': label, 'target': f'{module}::{function}', 'error': error[1]})
    for group in (pins, closure['inputs_sha256']):
        for name, expected in group.items():
            if sha(ROOT / name) != expected:
                raise ValueError(f'changed input: {name}')
    return {'verified': {'boundary': count, **closure['verified'], 'interleaved_primitive_work': verified},
            'strict_flags': ['--no-cheating', '--compile'], 'rejected': rejected,
            'inputs_sha256': {**pins, **closure['inputs_sha256']}, 'toolchain': toolchain}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temporary:
        print(json.dumps(check(Path(temporary)), indent=2, sort_keys=True))
