#!/usr/bin/env python3
"""Replay generic P-384 point doubling on the selected ARM64 client."""
import inspect  # Keep the standard module ahead of the ELF tooling's inspect.py.
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
for sibling in ('client-p384-order','client-p384-point-mul','client-p384'):
    sys.path.insert(0,str(HERE.parent/sibling))
from dispatch import CLIENT,REV,GROUP_METHOD,integration,relro,selected,static_bindings,P,B
from width import Counterexample
from native import EXEC,LEAVES,SLOTS,replay
from public_vectors import NAMES,run as vectors
from algebra import kernel
import triton

def sha(data):
    return hashlib.sha256(data).hexdigest()

def image(elf):
    data,_,sym=selected(elf);static_bindings(data,sym)
    rows,_=integration.native.elf.machine.symbols(data)
    for n in set((*EXEC,*LEAVES,*SLOTS.values(),*NAMES))-sym.keys():
        row,=[r for r in rows if r['symbol']==n]
        sym[n]=(row['address'],integration.native.elf._linked_data(data,row['address'],row['size'],5))
    table=relro(data,GROUP_METHOD,264)
    for off,n in SLOTS.items():
        if struct.unpack_from('<Q',table,off)[0]!=sym[n][0]:raise ValueError('wrong P-384 method slot')
    code={pc+i:b[i:i+4] for n in EXEC for pc,b in [sym[n]] for i in range(0,len(b),4)}
    return sym,code,table

def main(args):
    pred='proof/client-p384-point-mul/evidence.json'
    digest='70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e'
    if sha((ROOT/pred).read_bytes())!=digest:raise ValueError('changed native point-multiplication input')
    sym,code,table=image(args.elf)
    paths={};failures={}
    for alias in ('separate','in_place'):
        for z in ('unit','nonunit','infinity'):
            paths[alias+'_'+z]=replay(code,sym,GROUP_METHOD,table,alias,z)
            if z!='infinity':
                paths[alias+'_'+z+'_zero_y']=replay(code,sym,GROUP_METHOD,table,alias,z,zero_y=True)
        for z in ('unit','nonunit'):
            cuts=[int(c.split()[0],16) for c in paths[alias+'_'+z]['operations']]
            for fail in ['temp',*sorted(set(cuts))]:
                name=str(fail) if isinstance(fail,str) else hex(fail)
                failures[alias+'_'+z+'_'+name]=replay(code,sym,GROUP_METHOD,table,alias,z,fail=fail)['instructions']
    checks=[]
    for label,z,pc,word in (
       ('double_wrong_coordinate','unit',0x3d3e14,0xf9400f82),
       ('omit_curve_coefficient','unit',0x3d3e58,0xaa1803e2),
       ('general_slope_uses_sum_twice','nonunit',0x3d3ef0,0xaa1803e3),
       ('four_instead_of_eight_y_fourth','nonunit',0x3d40ac,0x52800042),
       ('store_y_in_x','nonunit',0x3d40f4,0xf9400aa0)):
        edited={**code,pc:word.to_bytes(4,'little')}
        try:replay(edited,sym,GROUP_METHOD,table,'in_place',z)
        except Counterexample:checks.append(label)
        else:raise ValueError('accepted '+label)
    files=[*sorted(HERE.glob('*.py')),HERE/'double.ml',HERE/'public.c',HERE.parent/'client-p384-point-mul/mulvectors.py',
           HERE.parent/'client-p384-point-mul/mulpath.py',HERE.parent/'client-p384/dispatch.py',
           HERE.parent/'client-p384-order/binding.py',HERE.parent/'client-p384-order/width.py',
           HERE.parent/'client-p384/fixture.S',ROOT/'experiments/static-sha256/check_primitive_vectors.py']
    return dict(schema=1,source_revision=REV,client_sha256=CLIENT,parents_sha256={pred:digest},public_entry=hex(sym['EC_POINT_dbl'][0]),
                simple_entry=hex(sym['ossl_ec_GFp_simple_dbl'][0]),method_table=hex(GROUP_METHOD),
                method_slots={str(off):n for off,n in SLOTS.items()},field_prime_hex=format(P,'x'),curve_b_hex=format(B,'x'),
                paths=paths,checked_failure_paths=failures,semantic_controls=checks,field_theorems=kernel(args,paths),
                public_vectors=vectors(args.elf,sym,args.clang,args.lld,args.qemu),triton_sha256=sha(Path(triton.__file__).read_bytes()),
                routine_sha256={n:sha(sym[n][1]) for n in (*EXEC,*LEAVES)},sources_sha256={str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in files})

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('elf',type=Path)
    p.add_argument('--hol',type=Path,default=os.environ.get('HOLLIGHT_DIR'),required='HOLLIGHT_DIR' not in os.environ)
    p.add_argument('--hol-fifo',type=Path);p.add_argument('--hol-include',type=Path,action='append',default=[])
    p.add_argument('--hol-shared',type=Path,default=None)
    p.add_argument('--clang',default='clang');p.add_argument('--lld',default='ld.lld');p.add_argument('--qemu',default='qemu-aarch64')
    print(json.dumps(main(p.parse_args()),indent=2,sort_keys=True))
