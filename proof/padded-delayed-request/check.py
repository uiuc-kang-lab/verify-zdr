"""Verify the delayed-request testers against fresh native packet and boundary exports."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RANK = HERE.parent / 'padded-rank-joint-law/check.py'
CONTROLS = [
    ('ignore_peer_selected_input', 'left_view', '(z.application)(h,(z.input)(h,mid))', '(z.application)(h,seq![])'),
    ('resume_request_with_response_key', 'left_view', 'k::wire(ctx.0,bit,keys.0)', 'k::wire(ctx.0,bit,keys.1)'),
    ('send_original_in_both_arms', 'prepare_body', 'cap,&record,false)', 'cap,&record,true)'),
    ('omit_second_worker_fee', 'comparison', '))<=left+right', '))<=left'),
]


def check(work):
    rank = runpy.run_path(str(RANK))
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    toolchain = rank['tools_identity'](verus)
    sha = rank['sha']
    driver = rank['load']('boundary', rank['BOUNDARY_CHECK'])
    native = rank['load']('roster', rank['ROSTER_BUILD'])
    source = HERE / 'delayed.rs'
    paths = [RANK, rank['BOUNDARY_CHECK'], rank['ROSTER_BUILD'], source, HERE / 'check.py',
             *(ROOT / 'tee/boundary/src').rglob('*.rs')]
    pins = {str(path.relative_to(ROOT)): sha(path) for path in paths}
    boundary, count = driver.boundary(work, verus)
    roster, closure = native.exports(work, boundary, verus)
    flags = rank['flags'](verus, boundary, roster)
    lib = work / 'lib.rs'
    lib.write_text('pub mod delayed;\n')
    original = source.read_text()
    module = work / 'delayed.rs'
    module.write_text(original)
    verified = driver.strict([*flags, '--no-cheating', '--compile', lib], work)
    rejected = []
    for label, function, old, new in CONTROLS:
        if original.count(old) != 1:
            raise ValueError(f'changed control anchor: {label}')
        module.write_text(original.replace(old, new))
        code, output = driver.run([*flags, '--verify-only-module', 'delayed', '--verify-function', function, lib], work)
        error = re.search(r'^error: (postcondition not satisfied|assertion failed|precondition not satisfied)', output, re.M)
        if code != 1 or not error or re.search(r'^error\[E|resource limit|timed out|internal error', output, re.M | re.I):
            raise ValueError(f'{label}: {output[-4000:]}')
        rejected.append({'change': label, 'target': function, 'error': error[1]})
    for group in (pins, closure['inputs_sha256']):
        for name, expected in group.items():
            if sha(ROOT / name) != expected:
                raise ValueError(f'changed input: {name}')
    return {'verified': {'boundary': count, **closure['verified'], 'delayed_request': verified},
            'strict_flags': ['--no-cheating', '--compile'], 'rejected': rejected, 'toolchain': toolchain,
            'inputs_sha256': {**pins, **closure['inputs_sha256']}}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
