#!/usr/bin/env python3
"""Recheck source-level seven-frame wire uniqueness and its public archive applications."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from cases import native_suffixes, require, synthetic
from stage import HERE, article

PARENTS = {
    'proof/client-session-frames/evidence.json':'492032405a1310a91fe9547fb9eb13362527f459571cb15e5c1c8ef253ea952f',
    'proof/noise-packets/native_relay_evidence.json':'be4e9d2a698f3084796270c470656878c90af20efe621507c6754c73caf74eee',
}
INPUTS = (
    'tee/boundary/src/offer.rs','tee/boundary/src/effects.rs','proof/client-session-frames/frames.rs',
    'proof/client-session-frames/session_frames.py','tee/release/observe_client_session.py',
    'tee/release/qualify_client_session.py','tee/release/qualify_offer.py',
    'proof/ideal-attestation/native_relay_stopping.py','proof/noise-packets/check_native_relay.py',
    'proof/model-decoder/interleaved_peers_evidence.json','proof/model-decoder/interleaved_model_answers_evidence.json',
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, work):
    return subprocess.run(args,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)


def verify(verus, root, work):
    base = article(root)
    text = base + '\n' + (HERE/'runner.rs').read_text()
    src = work/'directed.rs'
    src.write_text(text)
    flags = [verus,'--no-cheating','--edition','2021','--rlimit','60','--num-threads','1',
             '--triggers-mode','silent']
    exe = work/'directed'
    p = run([*flags,'--compile','-o',exe,src],work)
    require(p.returncode==0,p.stdout)
    found = re.search(r'verification results:: (\d+) verified, 0 errors',p.stdout)
    require(found and int(found[1])>=11,'missing clean proof summary')
    cases = [
        ('discard_payload','out.extend_from_slice(body);','', 'assertion failed'),
        ('reverse_next_phase','emit_ordered(payloads, i+1, !toward_service,',
         'emit_ordered(payloads, i+1, toward_service,','assertion failed'),
        ('omit_receive_stream','direction(left, false) == direction(right, false),','true,',
         'precondition not satisfied'),
        ('mistake_one_direction_for_the_journal','direction(bodies(a), false) == direction(bodies(b), false),',
         'true,','precondition not satisfied'),
    ]
    negatives = {}
    for name,old,new,diagnostic in cases:
        require(base.count(old)==1,'stale semantic control: '+name)
        mutant = work/'negative.rs'
        mutant.write_text(base.replace(old,new))
        p = run([*flags,'--crate-type','lib',mutant],work)
        if p.returncode==0 or diagnostic not in p.stdout or 'resource limit' in p.stdout:
            raise ValueError('unrelated semantic control '+name+': '+p.stdout)
        negatives[name] = diagnostic
    return exe, int(found[1]), negatives, digest(src)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources',type=Path,default=HERE.parents[1])
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    parser.add_argument('--out',type=Path,default=HERE/'evidence.json')
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    root = args.sources.resolve()
    verus = args.verus.resolve() if args.verus else None
    require(verus and verus.is_file(),'provide --verus or ZDR_VERUS')
    for path, expected in PARENTS.items():
        require(digest(root/path)==expected,'different predecessor '+path)
    with tempfile.TemporaryDirectory() as directory:
        exe,count,controls,staged = verify(verus,root,Path(directory))
        native = native_suffixes(root,exe)
        fixture = synthetic(root,exe)
    result = {
        'schema':'directed-session-wire-v1','parents_sha256':PARENTS,
        'native_fixture_suffixes':native,'synthetic_seven_frames':fixture,
        'strict_verified':count,'formal_controls':controls,'staged_article_sha256':staged,
        'article_sha256':{p.name:digest(p) for p in HERE.iterdir() if p.suffix in ('.py','.rs')},
        'inputs_sha256':{p:digest(root/p) for p in INPUTS},
        'verus_tools_sha256':{name:digest(verus.parent/name) for name in ('verus','rust_verify','vstd.vir','z3')},
        'scope':{'v2_frames':7,'generic_source_directional_streams':2,
                 'native_post_approval_frames_each':5,'native_sessions':len(native),
                 'actual_challenge_offer_approval_observed_here':False,
                 'source_journal_success_required':True,'certifies_syscall_timing_or_write_cuts':False,
                 'remote_service_receipt_consumption_proved':False,'uniform_deployment_law':False}}
    out = json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.check:
        require(args.out.read_text()==out,'different directed-wire receipt')
    else:
        args.out.write_text(out)
    print(f'{count} strict, {len(controls)} proof controls, {len(native)} five-frame sessions, 4 seven-frame fixtures; '+hashlib.sha256(out.encode()).hexdigest())


if __name__=='__main__':
    main()
