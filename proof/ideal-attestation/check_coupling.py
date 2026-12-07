#!/usr/bin/env python3
"""Check the measured-prelude coupling bound and compare pending public I/O on two epochs."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import check as base
import check_prelude as prelude


ARTICLE = base.HERE / 'coupling.rs'
VECTORS = base.HERE / 'blocked_vectors.rs'
FINITE = base.BOUNDARY / 'finite_oracle.rs'
PREVIOUS = base.HERE / 'prelude-evidence.json'
MATCH = 'if row.0==row.1 {rest(row.0.0,h.push(row.0.1))} else {power(width,k)}'
MUTATIONS = {
    'ignore_continuation_state': (MATCH, MATCH.replace('row.0==row.1', 'row.0.1==row.1.1')),
    'ignore_public_observation': (MATCH, MATCH.replace('row.0==row.1', 'row.0.0==row.1.0')),
    'discount_mismatch_suffix': (MATCH, MATCH.replace('power(width,k)', '0')),
    'discard_unused_tickets_at_stop': ('None => if test(h) {power(width,n)} else {0},',
                                       'None => if test(h) {1nat} else {0},'),
    'drop_local_discrepancy': ('n*cap*power(width,(n-1) as nat)}', '0nat}'),
    'assert_joint_timing_agreement': ('equal(r.1))==0);', 'equal(r.1))==2);'),
}


def verified_article(verus, work):
    article = work / ARTICLE.relative_to(base.ROOT)
    finite = work / FINITE.relative_to(base.ROOT)
    article.parent.mkdir(parents=True)
    finite.parent.mkdir(parents=True)
    shutil.copyfile(FINITE, finite)
    source = ARTICLE.read_text()
    article.write_text(source)
    args = [verus, '--no-cheating', '--crate-type', 'lib', '--triggers-mode', 'silent', article]
    checked = base.strict(args, work)
    controls = {}
    for name, (before, after) in MUTATIONS.items():
        if source.count(before) != 1:
            raise ValueError('ambiguous mutation: ' + name)
        article.write_text(source.replace(before, after))
        status, log = base.checked(args, work)
        diagnostic = re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)', log, re.M)
        if (not status or not diagnostic or 'coupling.rs:' not in log
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', log)
                or re.search(r'error\[E|timed? ?out|rlimit|resource limit|internal error', log, re.I)):
            raise ValueError(f'missing semantic rejection for {name}\n{log[-1200:]}')
        controls[name] = diagnostic[1]
    return checked, controls


def pending_calls(verus, rustc, work, prior):
    source = work / 'candidate'
    source.mkdir()
    _, _, prefix = prelude.stage(source)
    if prefix != prior['production_prefix_sha256']:
        raise ValueError('different production prelude')
    flags = [verus, '--no-cheating', '--crate-name', 'confined_boundary', '--crate-type', 'lib',
             '--rlimit', '60', '--num-threads', '4', '--triggers-mode', 'silent', source / 'src/lib.rs']
    count = base.strict(flags, source)
    if count != prior['combined_boundary_verified']:
        raise ValueError('different verified boundary')
    libs = ['-L', f'dependency={verus.parent}']
    subprocess.run([rustc, '--edition=2021', '--crate-name', 'confined_boundary', '--crate-type', 'lib',
                    *libs, '--extern', f'vstd={verus.parent}/libvstd.rlib', '--out-dir', source, source/'src/lib.rs'],
                   check=True, cwd=source)
    binary = source/'blocked-vectors'
    subprocess.run([rustc, '--edition=2021', *libs, '--extern', f'confined_boundary={source}/libconfined_boundary.rlib',
                    '-o', binary, VECTORS], check=True, cwd=source)
    result = subprocess.check_output([binary], text=True, timeout=60).strip()
    match = re.fullmatch(r'(\d+) runs, (\d+) paired observations, (\d+) written bytes, (\d+) epoch switches', result)
    if not match or tuple(map(int, match.groups())) != (36, 24408, 10216, 11828):
        raise ValueError('unexpected pending-call results: ' + result)
    return count, dict(zip(('runs', 'paired_observations', 'written_bytes', 'epoch_switches'), map(int, match.groups())))


def verify(verus, rustc, work):
    prior = json.loads(PREVIOUS.read_bytes())
    for path in (prelude.TEMPLATE, prelude.VECTORS, prelude.SOURCE, Path(prelude.__file__)):
        if base.sha(path) != prior['source_sha256'][path.name]:
            raise ValueError('measured candidate input differs: ' + path.name)
    for name, digest in prior['tools_sha256'].items():
        if base.sha(verus.parent / name) != digest:
            raise ValueError('measured candidate tool differs: ' + name)
    if base.sha(rustc) != prior['rustc_sha256']:
        raise ValueError('candidate compiler differs')
    count, controls = verified_article(verus, work)
    boundary, observations = pending_calls(verus, rustc, work, prior)
    inputs = (ARTICLE, VECTORS, FINITE, Path(__file__), Path(base.__file__), PREVIOUS)
    return {'inputs_sha256': {str(p.relative_to(base.ROOT)): base.sha(p) for p in inputs},
            'production_prefix_sha256': prior['production_prefix_sha256'],
            'strict_coupling_with_finite_laws': count, 'strict_candidate_with_boundary': boundary,
            'rejected_mutations': controls, 'pending_io': observations,
            'provider': 'deterministic local test provider', 'nitro_hardware': False}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus', type=Path, default=base.ROOT/'.tools/verus/verus-x86-linux/verus')
    parser.add_argument('--rustc', type=Path)
    args = parser.parse_args()
    rustc = args.rustc or Path(subprocess.check_output(['rustup','which','rustc'], text=True).strip())
    with tempfile.TemporaryDirectory() as tmp:
        result = verify(args.verus.resolve(),rustc.resolve(),Path(tmp))
    print(json.dumps(result,indent=2))
