"""Verify live protected results, the addressed fixed sender and the full stopped inequality."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / 'padded-interleaved-application'
RANK = PROOF / 'padded-rank-joint-law/check.py'
CONTROLS = [
    ('truncate_candidate_before_first_action', 'experiment', 'score',
     'sender::run::<D,B,C>(epochs,z,i::initial(z,q,backend,tape),fuel).history',
     'sender::run::<D,B,C>(epochs,z,i::initial(z,q,backend,tape),0).history'),
    ('swap_directional_key', 'ideal_sender', 'one', 'Flow::Request=>keys.0,Flow::Response=>keys.1',
     'Flow::Request=>keys.1,Flow::Response=>keys.1'),
    ('suppress_permitted_request', 'ideal_sender', 'one', 'i::Plan::Request(socket,Some(_),_)=>Some(Call{socket,flow:Flow::Request})',
     'i::Plan::Request(socket,Some(_),_)=>None'),
    ('retarget_native_sender', 'ideal_sender', 'Enrolled::publish', 'self.socket!=socket || !same', '!same'),
    ('encode_wrong_fixed_response', 'ideal_sender', 'send', 'stock::dummy(Direction::Responder,61440)',
     'stock::dummy(Direction::Responder,16392)'),
    ('retarget_enrolled_service', 'flights', 'enroll_fixed',
     'Enrolled::retain(socket,crate::ideal_sender::Flow::Response,complete.service)',
     'Enrolled::retain(0,crate::ideal_sender::Flow::Response,complete.service)'),
    ('omit_authenticated_caps', 'flights', 'enroll_fixed', 'if q!=16392 || r!=61440{return None;}',
     'if q!=16392{return None;}'),
    ('drop_original_outer_weight','setup','original_weight','if w==0{0}else{w*(common/m)}','if w==0{0}else{common/m}'),
    ('condition_away_censored_setup','setup','conditional','if z.censored{d}else','if z.censored{0}else'),
    ('replace_installed_ideal_history','setup','conditional',
     'let right=|u:w::Rows|e::installed::<N,D>(s,v.setup,v.tape,v.fuel,u).history;',
     'let right=|_:w::Rows|Seq::empty();'),
]


def stage(work, native):
    parent = runpy.run_path(str(PARENT / 'check.py'))
    lib, paths = parent['stage'](work, native)
    retry = lib.with_name('dynamic_retry.rs')
    old = retry.read_text()
    for name in ('product', 'within', 'numeric'):
        marker = f'\nproof fn {name}'
        if old.count(marker) != 1:
            raise ValueError(f'changed retry helper {name}')
        old = old.replace(marker, f'\npub proof fn {name}')
    retry.write_text(old)
    fragments = [HERE / 'client.in', HERE / 'enrollment.in']
    for module, fragment in zip(('client', 'flights'), fragments):
        with lib.with_name(module + '.rs').open('a') as out:
            out.write(fragment.read_text())
    files = [HERE / 'ideal_sender.rs', HERE / 'experiment.rs', HERE / 'setup.rs']
    with lib.open('a') as output:
        for path in files:
            shutil.copyfile(path, lib.with_name(path.name))
            output.write(f'pub mod {path.stem};\n')
    return lib, [*paths, PARENT / 'check.py', *files, *fragments]


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank['load']('boundary', rank['BOUNDARY_CHECK'])
    native = rank['load']('native', rank['ROSTER_BUILD'])
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    identity = rank['tools_identity'](verus)
    sha = rank['sha']
    receipt = PARENT / 'evidence.json'
    pins = json.loads(receipt.read_bytes())['inputs_sha256']
    for path in [receipt, HERE / 'check.py', HERE / 'ideal_sender.rs', HERE / 'experiment.rs',
                 HERE / 'setup.rs', HERE / 'client.in', HERE / 'enrollment.in']:
        pins[str(path.relative_to(ROOT))] = sha(path)
    for key, expected in pins.items():
        if sha(ROOT / key) != expected:
            raise ValueError(f'changed proof input {key}')
    with native.checkout_reads() as reads:
        lib, paths = stage(work, native.__dict__)
    for path in set(paths) | reads:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f'unqualified staging input: {path}')
    boundary, count = driver.boundary(work, verus)
    roster, closure = native.exports(work, boundary, verus)
    flags = rank['flags'](verus, boundary, roster)
    verified = driver.strict([*flags, '--no-cheating', '--compile', lib], work)
    rejected = []
    for name, module, fn, before, after in CONTROLS:
        path = lib.with_name(module + '.rs')
        original = path.read_text()
        if original.count(before) != 1:
            raise ValueError(f'changed mutation anchor {name}')
        path.write_text(original.replace(before, after))
        try:
            code, out = driver.run([*flags, '--verify-only-module', module, '--verify-function', fn, lib], work)
        finally:
            path.write_text(original)
        error = re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)', out, re.M)
        if code != 1 or not error or re.search(r'^error\[E|resource limit|timed out|internal error', out, re.M | re.I):
            raise ValueError(f'{name}: {out[-3000:]}')
        rejected.append({'mutation': name, 'target': f'{module}::{fn}', 'error': error[1]})
    for group in (pins, closure['inputs_sha256']):
        for key, expected in group.items():
            if sha(ROOT / key) != expected:
                raise ValueError(f'changed input {key}')
    return {'verified': {'boundary': count, **closure['verified'], 'online_ideal': verified},
            'strict_flags': ['--no-cheating', '--compile'], 'rejected': rejected,
            'inputs_sha256': {**pins, **closure['inputs_sha256']}, 'toolchain': identity}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(check(Path(temp)), indent=2, sort_keys=True))
