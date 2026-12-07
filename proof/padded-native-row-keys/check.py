"""Verify the native Noise endpoints against the reached sampled roster row."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RANK = HERE.parent / 'padded-rank-joint-law/check.py'
PREDECESSORS = ['padded-interleaved-roster','padded-sampled-handshake']
CONTROLS = [
    ('take_the_split_from_the_first_mix', 'keys', 'parked', 'm::mac::<P>(),j.second_pair::<P>().0)),',
     'm::mac::<P>(),j.first_pair().0)),'),
    ('use_the_request_slot_for_both_directions', 'keys', 'join', 'Some((s.receive_key(),s.send_key()))',
     'Some((s.receive_key(),s.receive_key()))'),
    ('match_the_responder_to_the_static_key', 'keys', 'emitted', 'two.take(32)==j.responder_ephemeral(),m::produced',
     'two.take(32)==j.names().1@,m::produced'),
    ('assign_the_static_raw_ticket_to_the_ephemeral', 'raw', 'identify', 'let j=c*t::width()+finite::rank(e);',
     'let j=c*t::width()+finite::rank(b);'),
]


def check(directory):
    rank = runpy.run_path(str(RANK))
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    toolchain = rank['tools_identity'](verus)
    sha = rank['sha']
    driver = rank['load']('boundary', rank['BOUNDARY_CHECK'])
    native = rank['load']('roster', rank['ROSTER_BUILD'])
    stage = runpy.run_path(str(HERE / 'stage.py'))
    lib, sources = stage['stage'](directory)
    pins = {}
    for name in PREDECESSORS:
        receipt = HERE.parent / name / 'evidence.json'
        sources.append(receipt)
        for rel, digest in json.loads(receipt.read_bytes())['inputs_sha256'].items():
            if rel in pins and pins[rel] != digest:
                raise ValueError(f'divergent predecessors: {rel}')
            pins[rel] = digest
    for path in [HERE / 'check.py', *sources]:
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
    return {'verified': {'boundary': count, **closure['verified'], 'native_row_keys': verified},
            'staged_sha256': {'lib.rs': sha(lib), 'native.rs': sha(directory / 'native.rs')},
            'strict_flags': ['--no-cheating', '--compile'], 'rejected': rejected,
            'inputs_sha256': {**pins, **closure['inputs_sha256']}, 'toolchain': toolchain}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temporary:
        print(json.dumps(check(Path(temporary)), indent=2, sort_keys=True))
