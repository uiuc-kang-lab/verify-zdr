#!/usr/bin/env python3
"""Check finite coverage bounds and apply them to the two public replay schedules."""
import argparse
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

from check_header_round_loss import header, parent, ROOT, HERE

sys.path.insert(0, str(ROOT / 'tee/release'))
from header_calibration import archive_bounds
from test_header_calibration import exhaustive

ARTICLE = HERE / 'header_overlap.rs'
PARENTS = {
    HERE / 'committed_header_writes_evidence.json': 'eb6aeb64decd29c6aee1e2f8a98b07de02ce26c0655f1d74523408ddab93fcb9',
    HERE / 'header_public_groups_evidence.json': 'f1aed64b3baad5db749d3d13bd99d98a263675f79c066286fdb3995a3f3daa17',
}
CONTROLS = (
    ('scan_bound', 'skip_reference_domination',
     'requires fits(common,a,b), fits(common,b,a),\n    ensures excess_sum(a,b,scan)',
     'requires fits(common,a,b),\n    ensures excess_sum(a,b,scan)'),
    ('partial_coverage', 'accept_unjustified_lower_counts', 'requires covered(a,known),', 'requires true,'),
    ('certificate_atom', 'reuse_a_repeated_label', 'if support(prior).contains(x) {out} else',
     'if false {out} else'),
    ('complete_scan', 'rescale_the_reference_by_its_own_total',
     'let r=atom(reference,x)*total;', 'let r=atom(reference,x)*weight(reference);'),
    ('partial_projection', 'use_more_tickets_than_the_source_row',
     'push((label(r),if n<w {n} else {w}))', 'push((label(r),n))'),
    ('overlap_bound', 'claim_one_extra_matched_ticket',
     'ensures excess_sum(a,b,a)+weight(common)<=weight(a)*weight(b),\n            excess_sum',
     'ensures excess_sum(a,b,a)+weight(common)+1<=weight(a)*weight(b),\n            excess_sum'),
)


def verify(work, verus):
    receipts = {}
    for path, digest in PARENTS.items():
        if parent.sha(path) != digest:
            raise ValueError('changed prerequisite ' + path.name)
        saved = json.loads(path.read_bytes())
        for field in ('parents_sha256', 'inputs_sha256'):
            for name, sha in saved[field].items():
                if parent.sha(ROOT / name) != sha:
                    raise ValueError('changed prerequisite source ' + name)
        for name, sha in saved['tools_sha256'].items():
            if parent.sha(verus.parent / name) != sha:
                raise ValueError('changed verifier tool ' + name)
        receipts[path.name] = saved

    base = [verus, '--crate-type', 'lib', '--num-threads', '1', '--triggers-mode', 'silent',
            '--no-cheating', '--out-dir', work]
    boundary = parent.strict([*base, '--compile', '--export', work / 'boundary.vir',
                              '--crate-name', 'confined_boundary', parent.BOUNDARY], work)
    staged = work / ARTICLE.name
    shutil.copyfile(ARTICLE, staged)
    flags = [*base, '--crate-name', 'header_overlap', '--import', f'confined_boundary={work}/boundary.vir',
             '--extern', f'confined_boundary={work}/libconfined_boundary.rlib']
    count = parent.strict([*flags, staged], work)
    rejects = {}
    for fn, name, old, new in CONTROLS:
        target_flags = [f for f in flags if f != '--no-cheating']
        diag = header.rejection(work, staged, staged, [*target_flags, '--verify-root', '--verify-function', '*'+fn], old, new)
        rejects[name] = {'function': fn, 'diagnostic': diag}
    cases = exhaustive()
    if cases != 5590:
        raise ValueError('finite case count changed')
    replay = receipts['committed_header_writes_evidence.json']['public_wire_replay']
    bounds = archive_bounds(replay['public_transfer_projection'])
    for observed in bounds.values():
        if [(r['tv_upper_numerator'], r['denominator']) for r in observed.values()] != [(2, 4), (0, 4)]:
            raise ValueError('unexpected finite replay bound')
    sources = [ARTICLE, Path(__file__).resolve(), ROOT / 'tee/release/header_calibration.py',
               ROOT / 'tee/release/test_header_calibration.py', ROOT / 'tee/boundary/src/finite_oracle.rs',
               ROOT / 'tee/boundary/src/receipt_public_law.rs', Path(header.rejection.__code__.co_filename)]
    return {'strict_boundary': boundary, 'strict_coverage': count, 'finite_cases': cases,
            'two_schedule_coverage': bounds, 'semantic_controls': rejects,
            'inputs_sha256': {str(src.relative_to(ROOT)): parent.sha(src) for src in sources},
            'parents_sha256': {str(p.relative_to(ROOT)): digest for p, digest in PARENTS.items()},
            'tools_sha256': receipts['header_public_groups_evidence.json']['tools_sha256']}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    args = parser.parse_args()
    if not args.verus:
        parser.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='header-overlap-') as tmp:
        result = verify(Path(tmp), args.verus.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
