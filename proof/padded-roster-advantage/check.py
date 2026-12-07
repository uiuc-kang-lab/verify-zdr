"""Check per-worker normalized advantage ceilings in the confirmed application."""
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
CONFIRMED = PROOF / 'padded-eager-confirmation'


def stage(work, native):
    lib, paths = runpy.run_path(str(CONFIRMED / 'stage.py'))['stage'](work, native)
    text = lib.read_text()
    # Source-delivery witnesses are separately compiled with their own VM2 crate.
    # Keep both confirmed worlds and their original application/retry theorems.
    if text.count('pub mod source_delivery;') != 1:
        raise ValueError('changed source-delivery module declaration')
    lib.write_text(text.replace('pub mod source_delivery;', '') + '\npub mod prices;pub mod normalized;\n')
    for original, module in [('prices.rs', 'prices.rs'), ('application.rs', 'normalized.rs')]:
        path = HERE / original
        shutil.copyfile(path, lib.with_name(module))
        paths.append(path)
    return lib, paths


def check(work):
    rank = runpy.run_path(str(PROOF / 'padded-rank-joint-law/check.py'))
    driver = rank['load']('vm2', rank['BOUNDARY_CHECK'])
    native = rank['load']('native', rank['ROSTER_BUILD'])
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    identity = rank['tools_identity'](verus)
    boundary, count = driver.boundary(work, verus)
    roster, closure = native.exports(work, boundary, verus)
    with native.checkout_reads() as reads:
        lib, paths = stage(work, native)
    flags = rank['flags'](verus, boundary, roster)
    sha = rank['sha']
    receipt = CONFIRMED / 'evidence.json'
    pins = json.loads(receipt.read_bytes())['inputs_sha256']
    for path in [receipt, HERE / 'check.py', *paths, *reads]:
        if path.is_file():
            name = str(path.relative_to(ROOT))
            if name in pins and sha(path) != pins[name]:
                raise ValueError(f'changed predecessor input: {name}')
            pins[name] = sha(path)
    tally = driver.strict([*flags, '--no-cheating', '--compile', lib], work)
    rejected = []
    for file, module, function, label, before, after in [
        ('prices.rs','prices','bound','discard_prior_worker_cost','total(caps.drop_last())+caps.last()', 'caps.last()'),
        ('normalized.rs','normalized','substitute','erase_failed_trials',
         'ensures d*traffic::dist(one,other)<=c*m*cap+d*(c*r+f)', 'ensures d*traffic::dist(one,other)<=c*m*cap+d*(c*r)'),
    ]:
        target = lib.with_name(file)
        original = target.read_text()
        if original.count(before) != 1:
            raise ValueError(label)
        target.write_text(original.replace(before, after))
        try:
            code, output = driver.run([*flags, '--verify-only-module', module, '--verify-function', function, lib], work)
        finally:
            target.write_text(original)
        error = re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)', output, re.M)
        if code != 1 or not error or re.search(r'resource limit|timed out|internal error|^error\[E', output, re.I | re.M):
            raise ValueError(label + '\n' + output[-3500:])
        rejected.append({'mutation': label, 'function': function, 'error': error[1]})
    for path, pin in {**pins, **closure['inputs_sha256']}.items():
        if sha(ROOT / path) != pin:
            raise ValueError(f'changed proof input: {path}')
    return {'verified': {'boundary': count, **closure['verified'], 'normalized_application': tally},
            'inputs_sha256': {**pins, **closure['inputs_sha256']}, 'toolchain': identity, 'rejected': rejected,
            'strict_flags': ['--no-cheating', '--compile']}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
