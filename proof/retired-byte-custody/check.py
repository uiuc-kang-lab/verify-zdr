#!/usr/bin/env python3
"""Strictly replay byte coverage, custody transfer and stopped-certificate invalidation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
INTERVAL = 'proof/retired-interval-coverage/evidence.json'
CUSTODY = 'proof/interleaved-epoch-custody/evidence.json'
PARENTS = {
    INTERVAL: '05ed91af92f099a4268a26551d040c7cc0bc0488c4bb50ef8a271e2787d5f77e',
    CUSTODY: '36d6910050e9d9cb61289ddcc3d17ee2c255a2ce192224424c7e09ffadc20a00',
}
CONTROLS = (
    ('keep_written_frame', 'e.kind==Kind::Write || e.kind==Kind::OutsideAccess',
     'false || e.kind==Kind::OutsideAccess', 'keep==stable'),
    ('confine_unknown_event_to_named_frame', 'if e.kind==Kind::Unknown || (e.frame==p.origin.pfn',
     'if (e.kind==Kind::Unknown && e.frame==p.origin.pfn) || (e.frame==p.origin.pfn', 'keep==stable'),
    ('lose_completed_clear_effect', 'e.bytes == 4096 ==> after == 0',
     'e.bytes > 4096 ==> after == 0', 'carry(xs,mem,r.frame'),
    ('allow_overlapping_enrollment_during_idle', '|| !fs.contains(f)', '|| true', 'post.epochs[k].claims[h]'),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def run(args, work):
    return subprocess.run(args, cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def replay(root, verus):
    parent = {}
    for path, digest in PARENTS.items():
        require(sha(root/path) == digest, 'different parent ' + path)
        parent[path] = json.loads((root/path).read_bytes())
    interval, custody = parent[INTERVAL], parent[CUSTODY]
    require(interval['parents_sha256'][CUSTODY] == PARENTS[CUSTODY] and
            interval['kernel_sha256'] == custody['kernel_sha256'], 'different custody/kernel')
    require(set(interval['profiles']) == {'original', 'framed'}, 'different profiles')
    for label, row in interval['profiles'].items():
        require(row['retired_interval_relative_to_close_sp'] == [-11016, -2848] and
                row['service_sha256'] == custody['profiles'][label]['service_sha256'], 'different worker interval')
    source = dict(custody['parent_modules_sha256'])
    source['proof/interleaved-epoch-custody/book.rs'] = custody['article_sha256']['book.rs']
    source['proof/retired-interval-coverage/interval.rs'] = interval['article_sha256']['interval.rs']
    tools = {k: sha(verus.parent/k) for k in interval['tools_sha256']}
    require(tools == interval['tools_sha256'] == custody['tools_sha256'], 'different verifier')
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        for path, digest in source.items():
            require(sha(root/path) == digest, 'different module ' + path)
            shutil.copyfile(root/path, work/Path(path).name)
        for name in ('custody.rs', 'vectors.rs'):
            shutil.copyfile(HERE/name, work/name)
        flags = [str(verus), '--no-cheating', '--num-threads', '1', '--edition', '2021',
                 '--rlimit', '30', '--triggers-mode', 'silent']
        pos = run([*flags, '--compile', 'vectors.rs', '-o', 'exercise'], work)
        verified = re.search(r'verification results:: (\d+) verified, 0 errors',pos.stdout)
        require(pos.returncode == 0 and verified, 'strict verification failed\n' + pos.stdout)
        vec = run([str(work/'exercise')],work)
        require(vec.returncode == 0,'boundary cases failed\n'+vec.stdout)
        windows, aliases, stale, partial = map(int, vec.stdout.split())
        path = work/'custody.rs'
        original = path.read_text()
        for label, before, after, diagnostic in CONTROLS:
            require(original.count(before) == 1, 'different control site ' + label)
            path.write_text(original.replace(before,after))
            bad = run([*flags, 'vectors.rs'],work)
            require(bad.returncode != 0 and re.search(r'\d+ verified, [1-9]\d* errors?',bad.stdout)
                    and diagnostic in bad.stdout and 'resource limit' not in bad.stdout.lower(),
                    'missing semantic rejection ' + label + '\n' + bad.stdout)
    return {
        'schema': 'retired-byte-custody-v1', 'parents_sha256': PARENTS,
        'parent_modules_sha256': source, 'kernel_sha256': interval['kernel_sha256'],
        'profiles': interval['profiles'], 'tools_sha256': tools,
        'article_sha256': {s:sha(HERE/s) for s in ('custody.rs','vectors.rs','check.py')},
        'verified': int(verified[1]), 'semantic_controls':[row[0] for row in CONTROLS],
        'theorems':['retained','still_credited','split','remaining','grant_snapshot',
                    'grant_interval_zero','idle_after_grant','idle_trace','from_clear_through_idle'],
        'vectors':{'stopped_schedules':windows,'overlapping_origin_revocations':aliases,
                   'recycled_pfn_and_lease':stale,'partial_certificates':partial},
        'scope':{'interval_bytes':8168,'frame_bytes':4096,'frame_memory_indexed_by_physical_frame_and_offset':True,
                 'requires_faithful_complete_event_history_and_physical_frame_effects':True,
                 'requires_origin_inventory_exclusive_ownership_alias_and_dma_controls':True,
                 'zero_at_authorized_grant_derived_from_earlier_clear':True,
                 'idle_successor_horizon_ends_at_reached_enrollment_or_transfer_on_frame':True,
                 'matching_write_reallocation_final_reference_or_outside_access_revokes_old_report':True,
                 'unknown_event_revokes_all_reports':True,'later_numeric_lease_does_not_revive_report':True,
                 'native_successor_publication':False,'deployed_cancellation_or_disposal_observed':False,
                 'physical_erasure':False},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources', type=Path, default=HERE.parents[1])
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    if not args.verus:
        parser.error('supply --verus or ZDR_VERUS')
    result = json.dumps(replay(args.sources.resolve(),args.verus.resolve()),indent=2,sort_keys=True)+'\n'
    if args.out:
        args.out.write_text(result)
    else:
        require(result == (HERE/'evidence.json').read_text(), 'different frozen result')


if __name__ == '__main__':
    main()
