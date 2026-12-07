"""Verify the failure continuation and its stopped full-tape charge."""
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
PARENT = PROOF / 'padded-online-ideal-publication'
RANK = PROOF / 'padded-rank-joint-law/check.py'
CONTROLS = [
    ('report_wait_as_failure', 'public_failure', 'quiet', 't::Visible::Fault(key) if key==k', 't::Visible::Wait(key) if key==k'),
    ('accept_crossed_terminal', 'public_failure', 'only_matching', 't::Visible::Fault(key) if key==k', 't::Visible::Fault(key) if true'),
    ('release_diagnostic_to_simulator', 'public_failure', 'one_hidden', 'let (n,v,r)=bare(policy)(erase(st),input,act,coin);',
     'let v0=erase(st);let own=v0.1.0;let taint=if st.1.0.1.is_some(){Watch{seen:own.seen.push(t::Visible::Denied),..own}}else{own};let (n,v,r)=bare(policy)((v0.0,(taint,v0.1.1)),input,act,coin);'),
    ('omit_actual_failed_vote', 'public_charge', 'charged', 'real_vote(tape)!=actual {1nat}', 'real_vote(tape) {1nat}'),
    ('choose_recovery_from_hidden_setup', 'public_charge', 'uniform', 'core:v.boot.policy.core,recover:api.recover', 'core:v.boot.policy.core,recover:v.boot.policy.recover'),
    ('erase_outer_censor_charge', 'public_charge', 'censored', 's::Outcome::Stopped(st)', 's::Outcome::Stopped(s::Stop{censored:false,..st})'),
]


def stage(work, native):
    lib, paths = runpy.run_path(str(PARENT / 'check.py'))['stage'](work, native)
    files = [HERE / 'public_failure.rs', HERE / 'public_charge.rs']
    with lib.open('a') as output:
        for path in files:
            shutil.copyfile(path, lib.with_name(path.name))
            output.write(f'pub mod {path.stem};\n')
    return lib, [*paths, PARENT / 'check.py', *files]


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank['load']('boundary', rank['BOUNDARY_CHECK'])
    native = rank['load']('native', rank['ROSTER_BUILD'])
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    identity = rank['tools_identity'](verus)
    sha = rank['sha']
    receipt = PARENT / 'evidence.json'
    pins = json.loads(receipt.read_bytes())['inputs_sha256']
    for path in [receipt, HERE / 'check.py', HERE / 'public_failure.rs', HERE / 'public_charge.rs']:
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
    return {'verified': {'boundary': count, **closure['verified'], 'public_exhaustion': verified},
            'strict_flags': ['--no-cheating', '--compile'], 'rejected': rejected,
            'inputs_sha256': {**pins, **closure['inputs_sha256']}, 'toolchain': identity}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(check(Path(temp)), indent=2, sort_keys=True))
