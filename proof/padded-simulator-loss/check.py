"""Qualify the cursor partition over the exact staged, pinned application bound."""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
JOINT = HERE.parent / 'padded-joint-schedule'
ROOT = HERE.parents[1]
spec = importlib.util.spec_from_file_location('bound_checker', JOINT / 'bound-check.py')
parent = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)


def check(exports, cache, work, focus):
    receipt = JOINT / 'bound-evidence.json'
    upstream = json.loads(receipt.read_bytes())
    for name, pin in upstream['inputs_sha256'].items():
        if parent.sha(ROOT / name) != pin:
            raise ValueError(name)
    deps, _, files = parent.load(JOINT/'check.py').stage(exports, cache, work)
    src = work / 'src'
    lib = src / 'lib.rs'
    kernel = HERE.parent / 'ideal-attestation'
    old = str(kernel / 'joint_environment.rs')
    body = lib.read_text()
    if body.count(old) != 1:
        raise ValueError('joint game kernel')
    lib.write_text(body.replace(old, str(kernel/'joint_game.rs')))
    with lib.open('a') as sink:
        for name in ['application', 'ideal', 'forward', 'network_ideal', 'population', 'bound', 'loss']:
            source = (HERE if name == 'loss' else HERE.parent/'shared-responder-v2' if name == 'forward' else JOINT) / (name + '.rs')
            shutil.copyfile(source, src / source.name)
            sink.write(f'pub mod {name};\n')
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    pins = json.loads((kernel/'joint_game_evidence.json').read_bytes())['tools_sha256']
    if any(parent.sha(verus.parent/k) != v for k,v in pins.items()):
        raise ValueError('tool digest')
    flags = [verus, '--crate-type','lib','--num-threads','1','--rlimit','40','--triggers-mode','silent',*deps]
    def run(args):
        return subprocess.run([*flags,*args,lib],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=800)
    good = run(['--verify-only-module','loss'] if focus else ['--no-cheating','--compile'])
    passed = re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not passed:
        raise ValueError(good.stdout[-8000:])
    if focus:
        return int(passed[1])
    controls = [('label_phase_zero_instead_of_actual_cursor','source_cursor','Some(l.2.c[q.address as int])','Some(r::origin())'),
                ('drop_uncovered_rows','account','&& !buckets(f,bins)(u)','&& false'),
                ('duplicate_a_phase_charge','partition','tally(law,hit,bins.drop_last())+b::passes',
                 'tally(law,hit,bins.drop_last())+1+b::passes')]
    source = src/'loss.rs'
    original = source.read_text()
    for label, function, old, new in controls:
        if old not in original:
            raise ValueError(label)
        source.write_text(original.replace(old,new))
        bad=run(['--verify-only-module','loss','--verify-function',function])
        if bad.returncode != 1 or not re.search(r'^error: (precondition not satisfied|postcondition not satisfied|assertion failed)', bad.stdout,re.M):
            raise ValueError(label+'\n'+bad.stdout[-3500:])
        source.write_text(original)
    if any(parent.sha(p)!=v for p,v in files.items()):
        raise ValueError('imports changed')
    return {'verified':int(passed[1]),'rejected_changes':[c[0] for c in controls],
            'inputs_sha256':{str(p.relative_to(ROOT)):parent.sha(p) for p in [HERE/'loss.rs',Path(__file__).resolve(),receipt,JOINT/'bound-check.py']}}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]),Path(sys.argv[2]),Path(tmp),'--focus' in sys.argv),indent=2,sort_keys=True))
