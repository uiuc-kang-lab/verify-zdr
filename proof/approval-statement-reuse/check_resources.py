#!/usr/bin/env python3
"""Verify the leaf/issuance replication corollary against the frozen approval article."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = 'e04c6322704cd44f613299eee578e4530b4b629105c6e624368345f48640c71a'
CONTROLS = [
    ('insert_unoccupied_message', 'book_bound',
     'book(calls, slots.drop_last()).union(row(calls, slots.last().sign_at))',
     'book(calls, slots.drop_last()).union(row(calls, slots.last().sign_at)).insert(seq![0u8])'),
    ('drop_per_leaf_ceiling', 'replication_capacity',
     '&&& forall|i: int| 0 <= i < slots.len() ==> (#[trigger] slots[i]).sign_at.len() <= per_leaf',
     '&&& forall|i: int| 0 <= i < slots.len() ==> (#[trigger] slots[i]).sign_at.len() <= per_leaf+1'),
    ('omit_last_signing_ordinal', 'replication_capacity',
     'if advantage::tagged(message) =>','if advantage::tagged(message) && k+1 < calls.len() =>'),
    ('clear_reached_hash_mismatch', 'slot_residual',
     'advantage::spare(p).len() > uncovered || advantage::hash_miss::<N>(p)',
     'advantage::spare(p).len() > uncovered'),
]

def check(root,verus,full):
    spec=importlib.util.spec_from_file_location('pinned_approval_reuse',HERE/'check.py')
    parent=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    if parent.digest(HERE/'evidence.json') != PARENT:
        raise ValueError('changed main approval statement reduction')
    old=json.loads((HERE/'evidence.json').read_text())
    rustc=root/'.tools/rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu/bin/rustc'
    own,_=parent.source_pins(root,verus,rustc)
    if own|parent.SOURCES != old['inputs_sha256'] or parent.PARENTS != old['parents_sha256']:
        raise ValueError('changed compiled proof sources')
    helper=parent.driver(root)
    source_pins={f'{parent.LEAF}/{p}':parent.digest(HERE/p) for p in ('resources.rs','check_resources.py','RESOURCES.md')}
    with tempfile.TemporaryDirectory(prefix='approval-signing-slots-') as temp:
        work=Path(temp)
        lib=parent.stage(root,work)
        if any(parent.digest(lib.parent/name) != h for name,h in old['staged_sha256'].items()):
            raise ValueError('different original compilation root')
        shutil.copyfile(HERE/'resources.rs',lib.parent/'resources.rs')
        with lib.open('a') as out:
            out.write('pub mod resources;\n')
        flags=helper.cmd(verus)
        source=(lib.parent/'resources.rs').read_text()
        if re.search(r'\b(?:assume|admit|axiom|external|external_body|assume_specification|unsafe|include|macro_rules)\b|#\[verifier',source):
            raise ValueError('unchecked construct in the modular supplement')
        full_count=None
        if full:
            full_count=helper.strict([*flags,'--no-cheating',lib],work)
            print(f'{full_count} full obligations verified',file=sys.stderr,flush=True)
        rc,log=helper.invocation([*flags,'--verify-only-module','resources',lib],work)
        match=re.search(r'^verification results:: (\d+) verified, 0 errors \(partial verification',log,re.M)
        if rc or not match:
            raise ValueError(log[-4000:])
        controls={}
        for name,fn,before,after in CONTROLS:
            controls[name]=helper.rejected(lib,work,flags,(name,'resources','resources',fn,before,after))
            print('rejected '+name,file=sys.stderr,flush=True)
    if source_pins!={k:parent.digest(HERE/Path(k).name) for k in source_pins}:
        raise ValueError('resource proof changed during replay')
    if full and full_count!=old['strict_join'] + int(match[1]):
        raise ValueError('combined strict run missed an obligation')
    return {'strict_join_with_resources':full_count,'schema':'approval-signing-slots/v1','parent_sha256':PARENT,'inputs_sha256':source_pins,
            'verified_extension':int(match[1]),'parent_full_join':old['strict_join'],'semantic_controls':controls,
            'scope':{'book':'resources::replication_capacity','threshold':'resources::approval_capacity',
                     'weighted_substitution':'resources::slot_residual','bounded_inventory':'Nleaf * Nissue',
                     'alignment':'report-tagged Sign at its actual chronological ordinal and public key',
                     'external_challenger_realization':True,'deployed_signature_count':None}}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=HERE.parents[1])
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'),required='ZDR_VERUS' not in os.environ)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--full',action='store_true',help='also reverify every predecessor and extension in one --no-cheating invocation')
    args=parser.parse_args()
    text=json.dumps(check(args.root.resolve(),args.verus.resolve(),args.full or args.check),indent=2,sort_keys=True)+'\n'
    if args.check and (HERE/'resource_evidence.json').read_text()!=text:
        raise ValueError('changed resource receipt')
    print(text,end='')

if __name__=='__main__':
    main()
