"""Verify addressed activation against the same generator and endpoint operations as the traffic proof."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(exports, roster, work, focus):
    receipt = PROOF / 'padded-simulator-traffic/evidence.json'
    pins = json.loads(receipt.read_bytes())['inputs_sha256']
    pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    manifest = json.loads((PROOF / 'padded-roster-v2/roster-exports.json').read_bytes())
    assets = {(exports if 'confined_boundary' in name else roster) / name: pin
              for name, pin in manifest['exports'].items()}
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    for name, pin in json.loads((PROOF / 'packet-traffic-privacy/evidence.json').read_bytes())['strict']['tools_sha256'].items():
        assets[verus.parent / name] = pin
    for p in [HERE/'check.py', HERE/'activation.rs']:
        pins[str(p.relative_to(ROOT))] = sha(p)
    def validate():
        if any(sha(ROOT / p) != h for p,h in pins.items()) or any(sha(p) != h for p,h in assets.items()):
            raise ValueError('source, verifier or export mismatch')
    validate()
    deps = ['-L',f'dependency={exports}','-L',f'dependency={roster}']
    for name,stem,directory in [('privacy_base','base',roster),('roster','roster',roster),('confined_boundary','confined_boundary',exports)]:
        deps.extend(['--extern',f'{name}={directory}/lib{name}.rlib','--import',f'{name}={directory}/{stem}.vir'])
    modules = [PROOF/'padded-channel-operations/operations.rs', PROOF/'padded-delivery-receipt/receipt.rs',
               PROOF/'padded-simulator-traffic/generator.rs', work/'activation.rs']
    lib = work / 'lib.rs'
    lib.write_text('\n'.join(f'#[path={json.dumps(str(p))}] pub mod {p.stem};' for p in modules))
    original = (HERE/'activation.rs').read_text()
    target = work/'activation.rs'
    target.write_text(original)
    def run(opts):
        return subprocess.run([verus,'--crate-type','lib','--num-threads','1','--rlimit','30',*deps,*opts,lib],
                              cwd=work,capture_output=True,text=True,timeout=360)
    good = run(['--verify-only-module','activation'] if focus else ['--no-cheating','--compile'])
    tally = re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not tally:
        raise ValueError((good.stdout+good.stderr)[-6500:])
    if focus:
        return int(tally[1])
    bad = [('respond_before_observed_end','respond','b.phase!=3 || !b.ended','b.phase!=3'),
           ('route_receipt_across_sockets','receipt','b.owner!=client.owner || b.phase!=4','b.phase!=4'),
           ('advance_on_exact_fill','Buffer::read','self.ended=remaining<budget','self.ended=remaining<=budget')]
    for label,function,old,new in bad:
        if original.count(old)!=1:
            raise ValueError(label)
        target.write_text(original.replace(old,new))
        attempt = run(['--verify-only-module','activation','--verify-function',function])
        log = attempt.stdout + attempt.stderr
        if attempt.returncode != 1 or not re.search(r'^error: (postcondition not satisfied|assertion failed|precondition not satisfied)',log,re.M) or re.search(r'resource limit|timed out|error\[E',log,re.I):
            raise ValueError(label+log)
    validate()
    return dict(verified=int(tally[1]),rejected_changes=[x[0] for x in bad],inputs_sha256=pins)


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(tmp),'--focus' in sys.argv),indent=2,sort_keys=True))
