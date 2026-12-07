"""Check the selected client's public allocation, online writer and deadline observer."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from native import replay
from stage import BANK, ENCODER, HEADER, HERE, NATIVE, PARENTS, sha, stage

INTERFACES = {
    'assurance/security-experiment.md': '33d9b9b5f6d37de523eea65d0c4211c25aa4d55a51ac637ca22d5b25b1d083a9',
    'proof/ideal-attestation/joint_environment.rs': '0f0f378236c74bb1b252ac400ad2adf51e831e5a5d3726729c355832380a0131',
    'proof/ideal-attestation/public_observer_projection.rs': '7724ac5534339fbadaecc16f3a2b9714a6b8da0ffa15dd5124fbab217a1380af',
    'proof/ideal-attestation/stopped_public_observer.rs': 'e9fe7025f0ffe4f2148512ac9c008485b59321aee71d7b596e9ed9d4d313c68c',
    'tee/nitro/src/bin/relay.rs': '55240d798b40a92a00bed4d4db19ed38b6c3fa416559ec03bc488bba2201fdfd',
}
MUTATIONS = {
    'allow_late_head': ('layout_capture', 'receive', 'if ok && r.occurred==r.delivered=>', 'if ok=>'),
    'cross_generation': ('layout_capture', 'deliver', 'slot>=lanes.len() || lanes[slot].generation!=generation', 'slot>=lanes.len()'),
    'accept_null_allocator': ('layout_capture', 'receive', 'Event::Edge(RETURN,_)=>Phase::Closed,\n            Event::Layout', 'Event::Edge(RETURN,_)=>prev,\n            Event::Layout'),
    'wrong_packet_length': ('header', 'matches_public', 'owner==h.owner && len==h.size as usize}', 'owner==h.owner}'),
    'credit_different_histories': ('layout_deadline', 'conditional_gap', 't.overlap+if covered(p,k,f){w}else{0nat}', 't.overlap+w'),
}
COUNT = re.compile(r'^verification results:: (\d+) verified, 0 errors$', re.M)
FAIL = re.compile(r'^error: (postcondition not satisfied|assertion failed|precondition not satisfied)', re.M)


def verify(args, cwd):
    return subprocess.run(list(map(str, args)), cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def check(root, work, verus, client):
    entry = stage(root, work, verus)
    header = json.loads((root / HEADER).read_bytes())
    bank = json.loads((root / BANK).read_bytes())
    encoder = json.loads((root / ENCODER).read_bytes())
    for path, digest in INTERFACES.items():
        if sha(root / path) != digest:
            raise ValueError('changed V1 source ' + path)
    if any(header[key] != bank[key] for key in ('images', 'tools_sha256', 'rustc_sha256', 'production_tree_sha256')):
        raise ValueError('different returned bank source, images or toolchain')
    if header['images'] != encoder['images']:
        raise ValueError('different encoder image')
    for parent in (header, bank, encoder):
        for path, digest in parent['inputs_sha256'].items():
            if sha(root / path) != digest:
                raise ValueError('changed parent input ' + path)
    for tool, digest in header['tools_sha256'].items():
        if sha(verus.parent / tool) != digest:
            raise ValueError('changed verifier ' + tool)
    rust = Path(subprocess.check_output(['rustup', 'which', 'rustc'], text=True).strip())
    if sha(rust) != header['rustc_sha256']:
        raise ValueError('changed compiler')
    native = replay(root, client)
    print('replayed selected binary allocation and header cuts', file=sys.stderr, flush=True)
    base = [verus, '--crate-name', 'confined_boundary', '--crate-type', 'lib', '--num-threads', '1',
            '--triggers-mode', 'silent', '--rlimit', '55', '-V', 'spinoff-all']
    result = verify([*base, '--no-cheating', '--compile', entry], work)
    count = COUNT.search(result.stdout)
    if result.returncode or not count or 'partial verification' in result.stdout:
        raise ValueError(result.stdout[-7000:])
    print(count.group(), file=sys.stderr, flush=True)
    controls = {}
    for label, (module, function, old, new) in MUTATIONS.items():
        path = entry.with_name(module + '.rs')
        clean = path.read_text()
        if clean.count(old) != 1:
            raise ValueError('changed negative control ' + label)
        path.write_text(clean.replace(old, new))
        try:
            bad = verify([*base, '--verify-only-module', module, '--verify-function', '*' + function, entry], work)
        finally:
            path.write_text(clean)
        if not bad.returncode or not FAIL.search(bad.stdout) or re.search(r'error\[E|resource limit|timed out|internal error', bad.stdout, re.I):
            raise ValueError(label + ' failed to falsify its claim\n' + bad.stdout[-3500:])
        controls[label] = module + '::' + function
        print('rejected ' + label, file=sys.stderr, flush=True)
    from runtime import exercise
    normal = exercise(root, work / 'fixture', work / 'libconfined_boundary.rlib', verus)
    return {
        'schema': 'public-allocation-header/v1', 'parents_sha256': PARENTS, 'interfaces_sha256': INTERFACES,
        'images': header['images'], 'production_tree_sha256': header['production_tree_sha256'],
        'tools_sha256': header['tools_sha256'], 'rustc_sha256': header['rustc_sha256'],
        'inputs_sha256': {str(p.relative_to(root)): sha(p) for p in sorted(HERE.iterdir()) if p.suffix in {'.md', '.py', '.rs'}},
        'staged_sha256': {p.name: sha(p) for p in sorted(entry.parent.glob('*.rs'))},
        'strict_no_cheating': int(count[1]), 'semantic_controls': controls, 'ordinary': normal, 'native': native,
        'scope': {
            'public_input': 'registered slot and generation, requested allocation size, call and return edges, synchronous reached first-header edge',
            'negative_deadline': 'same complete available prefix and simulator coins by the binding deadline; different required latched predictions',
            'lower_bound': 'absolute acceptance gap at least max(0, overlap minus real misses) / (2 * total pair weight)',
            'online': 'public permit and original writer/monitor; private packet first bound after the observed prefix',
            'continuation': 'matched authentic packet, honest receiver and continuing key holder on the original typed application',
            'unknown_pending_io': True, 'deployment_event_delivery': None, 'installed_responder': None,
            'arbitrary_native_experiment_law': None, 'production_time_law': None, 'v1_epsilon': None,
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=HERE.parents[1])
    parser.add_argument('--verus', default=os.environ.get('ZDR_VERUS', 'verus'))
    parser.add_argument('--client', type=Path, required=True)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    verus = Path(shutil.which(args.verus) or args.verus).resolve()
    with tempfile.TemporaryDirectory(prefix='public-allocation-header-') as temp:
        result = check(args.root.resolve(), Path(temp), verus, args.client.resolve())
    out = HERE / 'evidence.json'
    if args.write:
        out.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    elif result != json.loads(out.read_bytes()):
        raise ValueError('public header evidence differs')
    print(json.dumps({k: result[k] for k in ('strict_no_cheating', 'semantic_controls', 'ordinary')}, sort_keys=True))


if __name__ == '__main__':
    main()
