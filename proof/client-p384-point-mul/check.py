#!/usr/bin/env python3
"""Replay the selected two-scalar P-384 point multiplication in the ordinary ARM64 client."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'client-p384-order'))
sys.path.insert(0,str(HERE.parent/'client-p384'))
from dispatch import CLIENT, GROUP_METHOD, REV, integration, relro, selected, static_bindings
from mulpath import EXEC,LEAVES,SLOTS,setup,finish
import triton
from points import ROUTES,EXTRA,replay as point_methods

def sha(data):
    return hashlib.sha256(data).hexdigest()

def image(elf):
    data,_,sym=selected(elf)
    static_bindings(data,sym)
    from mulvectors import NAMES
    symbols,_=integration.native.elf.machine.symbols(data)
    for n in set((*NAMES,*EXEC,*LEAVES,*SLOTS.values(),*ROUTES,*EXTRA,'BN_mod_mul'))-sym.keys():
        matches=[r for r in symbols if r['symbol']==n]
        if len(matches)!=1:raise ValueError(f'symbol {n} count {len(matches)}')
        row,=matches
        sym[n]=(row['address'],integration.native.elf._linked_data(data,row['address'],row['size'],5))
    table=relro(data,GROUP_METHOD,416)
    for off,n in SLOTS.items():
        if struct.unpack_from('<Q',table,off)[0]!=sym[n][0]:raise ValueError(f'wrong method slot {off}')
    if struct.unpack_from('<Q',table,224)[0]!=0:raise ValueError('unexpected point multiplication override')
    code={pc+i:b[i:i+4] for n in (*EXEC,*ROUTES) for pc,b in [sym[n]] for i in range(0,len(b),4)}
    return sym,code,table

def run(args):
    from itertools import product
    from loop import column,digit,more
    from mulpath import no_precomp_copy
    from mulvectors import run as public
    from hol import run as induction
    from width import Counterexample
    parents={'client-p384-products':'00082bc1a42eea3adf00b4a12cac4eb3fb93ebed12aea43c8f47a5705daeb8d9',
             'client-p384-wide-remainder':'711d7983da6dcf6754ddf7a38df0455e07b290dc1d0bf2ca6a0f4d662cdf173e',
             'client-p384-affine':'4ba386e34a3eb2fee7a154aad486102cf45400ca75d3a0f5b41792d154a977f7'}
    predecessors={'proof/'+n+'/evidence.json':h for n,h in parents.items()}
    if any(sha((ROOT/n).read_bytes())!=h for n,h in predecessors.items()):raise ValueError('changed native predecessor')
    sym,code,table=image(args.elf)
    from check_rng import bl
    for site,name in ((0x3cbc38,'BN_mod_mul'),(0x3cbc54,'BN_mod_mul'),(0x3cbc60,'EC_POINT_new'),
                      (0x3cbc84,'EC_POINT_mul'),(0x3cbca0,'EC_POINT_get_affine_coordinates')):
        bl(sym['ossl_ecdsa_simple_verify_sig'],site,sym[name][0])
    bl(sym['EC_POINT_mul'],0x3c7ae8,sym['ossl_ec_wNAF_mul'][0])
    f=lambda c,wq,wg:setup(c,sym,GROUP_METHOD,table,wq,wg)
    prepared={f'{wq},{wg}':f(code,wq,wg) for wq,wg in product(range(1,5),repeat=2)}
    outcome={}
    for empty,neg in ((True,False),(False,False),(False,True)):
        machine=setup(code,sym,GROUP_METHOD,table,4,4,True)
        outcome[f'empty={empty},inverted={neg}']=finish(machine,empty,neg)
    letters=[0,*range(1,16,2),*range(-1,-16,-2)]
    steps=0;checks=0
    for row,empty,neg in product(range(2),(False,True),(False,True)):
        for d in letters:
            steps+=digit(code,sym,GROUP_METHOD,table,row,empty,neg,d);checks+=1
        steps+=digit(code,sym,GROUP_METHOD,table,row,empty,neg,0,True);checks+=1
    rejects=[]
    controls=[
        ('wrong_generator_scalar',0x3cbc74,0xaa1a03e2,lambda c:f(c,1,1)),
        ('generator_used_for_public_table',0x3c97ec,0xf9401be1,lambda c:f(c,1,1)),
        ('even_table_progression',0x3c9838,0xaa0203e3,lambda c:f(c,3,2)),
        ('wrong_digit_index',0x3c9964,0x53021e89,lambda c:digit(c,sym,GROUP_METHOD,table,0,False,False,7)),
        ('lost_initial_accumulator_sign',0x3c995c,0x2a1f03fb,lambda c:digit(c,sym,GROUP_METHOD,table,1,True,False,-7)),
    ]
    for name,pc,op,action in controls:
        mutant={**code,pc:op.to_bytes(4,'little')}
        try:action(mutant)
        except Counterexample:rejects.append(name)
        else:raise ValueError('missed semantic mutation '+name)
    sources=[*sorted(HERE.glob('*.py')),HERE/'public.c',HERE/'horner.ml',HERE.parent/'client-p384-order/binding.py',
             HERE.parent/'client-p384-order/width.py',HERE.parent/'client-p384/fixture.S',HERE.parent/'client-p384/dispatch.py',
             ROOT/'experiments/static-sha256/check_primitive_vectors.py']
    return dict(schema=1,client_sha256=CLIENT,source_revision=REV,parents_sha256=predecessors,
                callback=dict(u1_product_call='0x3cbc38',u2_product_call='0x3cbc54',
                              point_allocation_call='0x3cbc60',point_mul_call='0x3cbc84',
                              fallback_call='0x3c7ae8',affine_x_call='0x3cbca0'),
                recoding_rows=[dict(index=i,point=pt,scalar=sc,bit_length_call='0x3c9218',
                                    recoder_call='0x3c9298',destination='lengths['+str(i)+']')
                               for i,pt,sc in ((0,'public Q','u2'),(1,'generator G','u1'))],
                group_method=hex(GROUP_METHOD),method_slots={str(i):n for i,n in SLOTS.items()},
                multiply_slot_offset=224,multiply_slot_value=0,selected_mul=hex(sym['ossl_ec_wNAF_mul'][0]),
                point_operations=point_methods(code,sym,GROUP_METHOD,table),named_group_copy_steps=no_precomp_copy(code,sym),table_setups=prepared,cleanup=outcome,
                column_steps={str(empty):column(code,sym,empty) for empty in (True,False)},
                continuation_steps={str(last):more(code,sym,last) for last in (True,False)},
                signed_digit_cases=checks,signed_digit_instructions=steps,letters=letters,
                closed_induction=induction(args.hol),semantic_controls=rejects,
                public_points=public(args.elf,sym,args.clang,args.lld,args.qemu),
                routine_sha256={n:sha(sym[n][1]) for n in (*EXEC,*LEAVES,*SLOTS.values(),*ROUTES,*EXTRA)},
                sources_sha256={str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in sources},
                triton_sha256=sha(Path(triton.__file__).read_bytes()))


if __name__=='__main__':
    import os
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('elf',type=Path)
    p.add_argument('--hol',type=Path,default=os.environ.get('HOLLIGHT_DIR'),required='HOLLIGHT_DIR' not in os.environ)
    p.add_argument('--clang',default='clang');p.add_argument('--lld',default='ld.lld');p.add_argument('--qemu',default='qemu-aarch64')
    print(json.dumps(run(p.parse_args()),indent=2,sort_keys=True))
