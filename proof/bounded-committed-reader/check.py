#!/usr/bin/env python3
"""Replay the fixed-workspace byte reconstruction against the two qualified stream articles."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

from replay_cases import run as fixtures

HERE = Path(__file__).resolve().parent
LEAF = 'proof/bounded-committed-reader'
OLD = 'proof/stopped-committed-reader'
TCP = 'proof/committed-tcp-reader/evidence.json'
PARENTS = {OLD + '/evidence.json': '34795b1483093e063dc0adf5f91cf909ebc6b0e0f1948b86462c52a4b0609351',
           TCP: 'f4c3617e584b7f0668af6f44854e6973f0155c0bfa885bc21f99cf89b7c56108'}
CONTROLS = [
    ('overwrite_old_backlog', 'ring', 'append', 'let target=index(head,used+i,capacity);',
     'let target=index(head,i,capacity);'),
    ('read_from_slot_zero', 'ring', 'drain', 'out[i]=self.store[index(head,i,capacity)];',
     'out[i]=self.store[index(0,i,capacity)];'),
    ('skip_copy_after_wrap', 'ring', 'index', 'else {offset-tail}', 'else {0}'),
    ('early_eof', 'bounded', 'apply', 'self.end || !self.shut || self.pending==0', 'self.end || self.pending==0'),
    ('other_direction', 'bounded', 'dispatch', '2*r.id + if r.to_service {1} else {0};',
     '2*r.id + if r.to_service {0} else {1};'),
    ('charge_returned_bytes_only', 'bounded', 'cost',
     'model_steps(rows)==observer::journal(rows).len()', 'model_steps(rows)==consumed(rows)'),
]

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def require(test, reason):
    if not test:
        raise ValueError(reason)

def verify(root, verus, work):
    parents = {}
    for name, expected in PARENTS.items():
        require(digest(root/name)==expected, f'changed parent {name}')
        parents[name] = json.loads((root/name).read_bytes())
    old = parents[OLD+'/evidence.json']
    tcp = parents[TCP]
    require(tcp['parents_sha256']['proof/stopped-native-fragment-driver/evidence.json']
            ==old['parents_sha256']['proof/stopped-native-fragment-driver/evidence.json']
            and old['images']==tcp['images'], 'native readers differ')
    for name, expected in old['inputs_sha256'].items():
        require(digest(root/name)==expected, f'changed stopped observer source {name}')
    sys.path.insert(0,str(root/OLD))
    loader = importlib.util.spec_from_file_location('committed_parent',root/OLD/'check.py')
    parent = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(parent)
    files = {LEAF+'/'+name: HERE/name for name in ('ring.rs','bounded.rs','runner.rs','replay_cases.py','check.py')}
    files.update({OLD+'/'+name:root/OLD/name for name in ('check.py','observer.rs','cursor.rs')})
    pins = {name:digest(path) for name,path in files.items()}
    entry = parent.stage(root,work,parent.read(root,verus))
    for name, expected in old['staged_sha256'].items():
        require(digest(work/name)==expected, f'changed predecessor stage {name}')
    for module in ('ring','bounded'):
        shutil.copyfile(HERE/(module+'.rs'), work/(module+'.rs'))
    with entry.open('a') as out:
        out.write('\npub mod ring;\npub mod bounded;\n')
    flags = [verus,'--edition','2021','--crate-name','bounded_reader','--crate-type','lib','--num-threads','1',
             '--triggers-mode','silent','--rlimit','40']
    positive=parent.run([*flags,'--no-cheating','--compile','--out-dir',work,entry],work).stdout
    match=re.search(r'^verification results:: (\d+) verified, 0 errors$',positive,re.M)
    require(match and 'partial verification' not in positive, positive)
    exe = work/'compare'
    parent.run(['rustc','--edition','2021','-L','dependency='+str(verus.parent),'--extern',
                'vstd='+str(verus.parent/'libvstd.rlib'),'--extern','bounded_reader='+str(work/'libbounded_reader.rlib'),
                '-o',exe,HERE/'runner.rs'],work)
    measured=fixtures(exe,tcp)
    controls={}
    for name,module,fn,old_text,new_text in CONTROLS:
        path=work/(module+'.rs')
        before=path.read_text()
        require(before.count(old_text)==1, 'ambiguous mutation '+name)
        path.write_text(before.replace(old_text,new_text))
        try:
            result=parent.run([*flags,'--verify-only-module',module,'--verify-function','*'+fn,entry],work,False)
        finally:
            path.write_text(before)
        log=result.stdout
        diagnostic=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied|invariant not satisfied at end of loop body)',log,re.M)
        require(result.returncode and diagnostic and re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
                and module+'.rs:' in log and not re.search(r'error\[E|resource limit|timed out|internal error',log,re.I), name+'\n'+log)
        controls[name]=module+'::'+fn
        print('rejected '+name,file=sys.stderr,flush=True)
    require(pins=={name:digest(path) for name,path in files.items()},'source changed during replay')
    return {'schema':'bounded-committed-reader/v1','parents_sha256':PARENTS,'inputs_sha256':pins,
            'images':old['images'],'packet_game_sha256':old['packet_game_sha256'],'tools_sha256':old['tools_sha256'],
            'strict_join':int(match[1]),'negative_controls':controls,'fixture':measured,
            'scope':{'returns':'bounded::dispatch','all_prefixes':'bounded::protocol_input_budget',
                     'copy_iterations':'2 * consumed + unread across registered lanes',
                     'max_from_delivered_budget':'2 * b + sum of provisioned lane capacities',
                     'routing':'direct public lifetime and direction index','allocates_in_step':False,
                     'needs_valid_receiver_commitment':True,'needs_ordinary_preallocated_storage':True,
                     'includes_original_ciphertext_generation':False,'deployment_time':None}}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=HERE.parents[1])
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'),required=not os.environ.get('ZDR_VERUS'))
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='bounded-commits-') as tmp:
        receipt=verify(args.root.resolve(),args.verus.resolve(),Path(tmp))
    body=json.dumps(receipt,indent=2,sort_keys=True)+'\n'
    if args.check:
        require((HERE/'evidence.json').read_text()==body,'receipt differs')
    print(body,end='')

if __name__=='__main__':
    main()
