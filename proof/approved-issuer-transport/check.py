"""Replay successful approved client / original service transport agreement and controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from stage import HERE, once, stage

GRAPH = HERE.parent / 'response-token-budget/provider-graph-evidence.json'
GRAPH_SHA = '7d53ba1b1c79ef8adea17a5d42e48502602ba6cb5456cc761e4dc5ef00cfae70'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(source, work, verus):
    if sha(GRAPH) != GRAPH_SHA:
        raise ValueError('unexpected provider graph receipt')
    pins = json.loads(GRAPH.read_text())['tools_sha256']
    if any(sha(verus.parent / name) != digest for name, digest in pins.items()):
        raise ValueError('different verifier toolchain')
    stage(source, work)
    flags = [verus, '--crate-type', 'lib', '--num-threads', '1', '--rlimit', '60', '--triggers-mode', 'silent']
    def verify(extra):
        return subprocess.run([*flags, *extra, work / 'lib.rs'], cwd=work, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    strict = verify(['--no-cheating'])
    match = re.search(r'^verification results:: ([1-9]\d*) verified, 0 errors$', strict.stdout, re.M)
    if strict.returncode or not match:
        raise ValueError(strict.stdout)
    staged = {p.name: sha(p) for p in sorted(work.glob('*.rs'))}
    target = work / 'exchange.rs'
    original = target.read_text()
    controls = {}
    for name, old, new in (
            ('wrong direction', 'c.send_key()==s.receive_key()', 'c.send_key()==s.send_key()'),
            ('different responder flight', 'accepted.finish(&second)?', 'accepted.finish(&first)?')):
        target.write_text(once(original, old, new))
        try:
            result = verify(['--verify-only-module', 'exchange', '--verify-function', '*connect'])
        finally:
            target.write_text(original)
        failures = re.findall(r'^error: (precondition not satisfied|postcondition not satisfied)$', result.stdout, re.M)
        if (not result.returncode or not failures or 'exchange.rs:' not in result.stdout or
                not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', result.stdout) or
                re.search(r'error\[E|timed out|resource limit', result.stdout, re.I)):
            raise ValueError(name + '\n' + result.stdout)
        controls[name] = sorted(set(failures))
    return {'provider_graph_sha256': GRAPH_SHA,
            'source_transport_handoff_sha256': sha(HERE.parent / 'noise-packets/source_transport_handoff.rs'), 'strict_verified': int(match[1]),
            'semantic_controls': controls, 'staged_modules_sha256': staged, 'tools_sha256': pins,
            'inputs_sha256': {n: sha(HERE / n) for n in
                              ('check.py', 'stage.py', 'exchange.rs', 'issued.rs', 'traffic.rs.in', 'keys.rs.in', 'registered-inputs.json')}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('registered_src', type=Path)
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    args = parser.parse_args()
    if not args.verus:
        parser.error('source scripts/env.sh or provide --verus')
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(args.registered_src, Path(work), args.verus.resolve()), sort_keys=True, indent=2))
