"""Verify the application-to-experiment V3 transition witnesses using qualified exports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GAME = HERE.parent / 'v3-length-experiment'
BRIDGE = HERE.parent / 'v3-application-experiment'
APP = HERE.parent / 'v3-application-length'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(lower, app, work):
    for name, expected in json.loads((BRIDGE / 'evidence.json').read_bytes())['inputs_sha256'].items():
        if sha(ROOT / name) != expected:
            raise ValueError(name)
    game = json.loads((GAME / 'evidence.json').read_bytes())
    for name, expected in game['inputs_sha256'].items():
        if sha(ROOT / name) != expected:
            raise ValueError(name)
    receipt = json.loads((APP / 'evidence.json').read_bytes())
    sys.path.insert(0, str(APP))
    import check_application_length as application
    api = application.parent.receiver
    _, _, closure = api.authenticated_inputs()
    prior = application.parent.registered.authenticate(application.parent.HERE / 'continuity-evidence.json', application.parent.TRANSPORT_RECORD)
    if api.stopped.previous.manifest(lower, closure['dependency_closure']) != prior['application_exports_sha256']:
        raise ValueError('different lower application graph')
    imports = []
    for crate in [*closure['dependency_closure']['committed_application'], 'committed_application']:
        location = app if crate == 'committed_application' else lower
        for extension, flag, prefix in [('vir', '--import', ''), ('rlib', '--extern', 'lib')]:
            name = f'{prefix}{crate}.{extension}'
            path = location / name
            if crate == 'committed_application' and sha(path) != receipt['compiler_exports_sha256'][name]:
                raise ValueError(name)
            imports += [flag, f'{crate}={path}']
    verus = Path(os.environ['ZDR_VERUS'])
    pins = json.loads((ROOT/'proof/response-header-choice/evidence.json').read_bytes())
    for name, digest in pins['tools_sha256'].items():
        if sha(verus.parent / name) != digest:
            raise ValueError(name)
    lib = work / 'lib.rs'
    lib.write_text(f'#[path="{ROOT}/proof/ideal-attestation/joint_environment.rs"] mod joint;\n'
                   f'#[path="{GAME}/experiment.rs"] mod experiment;\n#[path="{BRIDGE}/bridge.rs"] mod bridge;\nmod invariant;\n')
    bridge = work / 'invariant.rs'
    original = (HERE / 'invariant.rs').read_text()
    bridge.write_text(original)
    flags = [verus, '--crate-type', 'lib', '--num-threads', '1', '--triggers-mode', 'silent',
             '-L', f'dependency={lower}', *imports, '--out-dir', work]
    def check(extra):
        return subprocess.run([*flags,*extra,lib], cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    good = check(['--no-cheating', '--compile'])
    count = re.search(r'^verification results:: (\d+) verified, 0 errors$', good.stdout, re.M)
    if good.returncode or not count:
        raise RuntimeError(good.stdout[-5000:])
    controls = [('submit', 'app.submit_v3(n)', 'app.submit_v3(Notice{owner:n.owner,record_bytes:n.record_bytes ^ 1})'),
                ('prepare','app.prepare_v3(a)', 'app.prepare_v3(Address{context:a.context ^ 1,..a})')]
    for method, before, after in controls:
        if original.count(before) != 1:
            raise ValueError(before)
        bridge.write_text(original.replace(before, after))
        bad = check(['--verify-only-module', 'invariant', '--verify-function', method])
        if bad.returncode != 1 or not re.search(r'^error: (assertion failed|postcondition not satisfied)',bad.stdout,re.M) or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',bad.stdout):
            raise RuntimeError(bad.stdout[-4000:])
    return {'verified':int(count[1]), 'rejected_changes':['alter_proposed_length','prepare_other_context'],
            'inputs_sha256': {str(p.relative_to(ROOT)):sha(p) for p in (BRIDGE/'evidence.json',APP/'evidence.json',GAME/'evidence.json',HERE/'invariant.rs',Path(__file__))}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lower_exports',type=Path)
    parser.add_argument('application_exports',type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(args.lower_exports.resolve(),args.application_exports.resolve(),Path(tmp)),indent=2,sort_keys=True))
