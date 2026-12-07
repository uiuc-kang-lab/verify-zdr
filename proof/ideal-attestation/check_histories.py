#!/usr/bin/env python3
"""Verify the approval bound for archives selected from prior observations."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile

import check as baseline


ARTICLE = baseline.HERE / 'histories.rs'
PREDECESSOR = baseline.HERE / 'evidence.json'
CONTROLS = (
    ('choose_archive_after_drawing_nonce', '&& h.outcomes[i].0.epochs==h.archive', '', 'adaptive_acceptance'),
    ('use_one_entry_per_archive', '+ h.archive.len()*h.atom_cap', '+ h.atom_cap', 'adaptive_acceptance'),
    ('ignore_history_likelihood', 'h.archive.len()*dist::weight(h.outcomes)', 'h.archive.len()', 'uniform_charge'),
    ('ignore_exceptional_issuance', 'exposure(histories)+exceptions::<A,N>(trials(histories))*sample::space()',
     'exposure(histories)', 'adaptive_uniform_gap'),
)


def verify(verus, work):
    # The base checker exports the same strictly verified production library and
    # exercises its fixed-history theorem and source-level controls.
    previous = json.loads(PREDECESSOR.read_bytes())
    for path, digest in previous['repository_inputs'].items():
        if baseline.sha(baseline.ROOT / path) != digest:
            raise ValueError(f'fixed-history proof input changed: {path}')
    evidence = baseline.source(verus, work)
    if evidence != previous['verified']['source']:
        raise ValueError('fixed-history source replay differs from its published receipt')
    args = [verus, '--crate-type', 'lib', '--crate-name', 'adaptive_archive', '--no-cheating',
            '--triggers-mode', 'silent', '--num-threads', '4', '--import', f'confined_boundary={work}/boundary.vir',
            '--extern', f'confined_boundary={work}/libconfined_boundary.rlib', '-L', f'dependency={work}']
    count = baseline.strict([*args, '--compile', '--out-dir', work, ARTICLE], work)
    # The base check's temporary setup.rs ends with a negative control. Restore
    # the real module for every derived check in this directory.
    shutil.copyfile(baseline.ARTICLE, work / 'setup.rs')
    src = ARTICLE.read_text()
    mutant = work / 'histories.rs'
    refused = {}
    for name, before, after, theorem in CONTROLS:
        if src.count(before) != 1:
            raise ValueError(f'ambiguous control {name}')
        modified = src.replace(before, after)
        mutant.write_text(modified)
        start = modified.index('pub proof fn ' + theorem)
        end = modified.index('\n}', start)
        first, last = (modified.count('\n', 0, t) + 1 for t in (start, end))
        status, log = baseline.checked([*args, mutant], work)
        locations = [int(v) for v in re.findall(r'histories\.rs:(\d+):', log)]
        diagnostic = re.search(r'^error: (postcondition not satisfied|precondition not satisfied|assertion failed)', log, re.M)
        if (not status or not diagnostic or not any(first <= n <= last for n in locations)
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', log)
                or re.search(r'error\[E|timed? ?out|rlimit|resource limit|internal error', log, re.I)):
            raise ValueError(f'missing semantic rejection for {name} in {theorem}\n{log[-1500:]}')
        refused[name] = theorem
    return {'fixed_history_receipt_sha256': baseline.sha(PREDECESSOR),
            'inputs_sha256': {p.name: baseline.sha(p) for p in (ARTICLE, Path(__file__), baseline.ARTICLE)},
            'tools_sha256': evidence['tools_sha256'], 'boundary_verified': evidence['strict_boundary'],
            'fixed_history_verified': evidence['strict_article'], 'fixed_history_controls': len(evidence['semantic_controls']),
            'combined_article_verified': count, 'adaptive_controls': refused}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus', type=Path, default=baseline.ROOT / '.tools/verus/verus-x86-linux/verus')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        result = verify(args.verus.resolve(), Path(directory))
    print(json.dumps(result, indent=2))
