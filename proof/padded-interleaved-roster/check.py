"""Verify the roster and its single-worker packet testers against the original native exports."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DELAYED = HERE.parent / 'padded-delayed-request'
RANK = HERE.parent / 'padded-rank-joint-law/check.py'
CONTROLS = [
    ('answer_the_challenged_send_locally', 'machine', 'segment',
     'if intercept(x,z,s,cmd) {\n            Cut::Send', 'if false {\n            Cut::Send'),
    ('restart_a_closed_sender', 'machine', 'ordered',
     's.phases[i as int] is Waiting=>', '(s.phases[i as int] is Waiting || s.phases[i as int] is Ended)=>'),
    ('suppress_the_selected_response', 'tester', 'faithful',
     '|request:d::Frame|operand(after(x,z,h,true,cut,request))', '|request:d::Frame|None'),
    ('drop_the_observer_vote', 'tester', 'faithful',
     'Cut::End(last)=>(z.vote)(last)', 'Cut::End(last)=>false'),
    ('erase_earlier_channel_fees', 'hybrid', 'comparison',
     'r::sum(last.start.law,|j:nat|previous(seq![t::channel::<P>(last,j,false)]+after))', '0nat'),
    ('discard_normalized_worker_caps', 'normalized', 'comparison',
     '<= support::mass(h::laws(s))*prices::total(caps)', '<=0nat'),
    ('make_resumed_fuel_free', 'work', 'budget', 'Cut::Send(_,_,_,n)=>n', 'Cut::Send(_,_,_,n)=>n+1'),
]


def stage(directory):
    modules = [DELAYED / 'delayed.rs', HERE.parent / 'padded-roster-advantage/prices.rs',
               *(HERE / f'{name}.rs' for name in ('machine', 'tester', 'work', 'hybrid', 'normalized'))]
    for path in modules:
        shutil.copyfile(path, directory / path.name)
    return modules


def check(directory):
    rank = runpy.run_path(str(RANK))
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    toolchain = rank['tools_identity'](verus)
    sha = rank['sha']
    driver = rank['load']('boundary', rank['BOUNDARY_CHECK'])
    native = rank['load']('roster', rank['ROSTER_BUILD'])
    parent = DELAYED / 'evidence.json'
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
    return {'verified': {'boundary': count, **closure['verified'], 'interleaved_roster': verified},
            'strict_flags': ['--no-cheating', '--compile'], 'rejected': rejected,
            'inputs_sha256': {**pins, **closure['inputs_sha256']}, 'toolchain': toolchain}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temporary:
        print(json.dumps(check(Path(temporary)), indent=2, sort_keys=True))
