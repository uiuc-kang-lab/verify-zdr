#!/usr/bin/env python3
"""Replay the original two-table P-384 batch affine pass."""
import inspect
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
for sibling in ('client-p384-point-double','client-p384-order','client-p384-point-mul','client-p384'):
    sys.path.append(str(HERE.parent/sibling))
from dispatch import CLIENT,REV,P,GROUP_METHOD,selected,relro,static_bindings,integration
from loops import BATCH,SLOTS,EXEC,LEAVES,PREFIX,REVERSE,FINAL,Trace,full,local
from width import Counterexample
from batch_vectors import NAMES,run as vectors
from algebra import execute_article
import triton

def sha(b):return hashlib.sha256(b).hexdigest()

def image(elf):
    data,_,sym=selected(elf);static_bindings(data,sym)
    rows,_=integration.native.elf.machine.symbols(data)
    for name in set((*EXEC,*LEAVES,*NAMES))-sym.keys():
        row,=[r for r in rows if r['symbol']==name]
        sym[name]=(row['address'],integration.native.elf._linked_data(data,row['address'],row['size'],5))
    table=relro(data,GROUP_METHOD,304)
    for offset,name in SLOTS.items():
        if struct.unpack_from('<Q',table,offset)[0]!=sym[name][0]:raise ValueError('wrong batch or field method slot')
    return sym,{pc+i:body[i:i+4] for n in EXEC for pc,body in [sym[n]] for i in range(0,len(body),4)},table

def callsite(code,sym,table):
    from loops import GROUP,CTX,POINTS
    m=Trace(code,sym,GROUP_METHOD,table,3,0)
    m.put('x24',GROUP);m.put('x19',3);m.put('x25',POINTS)
    sp=m.ptr('sp');m.mem(sp+16,8,CTX);m.start(0x3c9860);m.run(sym[BATCH][0])
    m.args(GROUP,3,POINTS,CTX);m.check(m.reg('x30')==0x3c9884)
    return dict(caller='ossl_ec_wNAF_mul',method_load='0x3c9864',call='0x3c9880',return_to='0x3c9884',
                callee=hex(sym[BATCH][0]),method_table=hex(GROUP_METHOD),method_slot=216)

def main(args):
    parents={}
    for name,pin in (('point-mul','70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e'),
                     ('mont-context','1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5'),
                     ('affine','4ba386e34a3eb2fee7a154aad486102cf45400ca75d3a0f5b41792d154a977f7')):
        path=f'proof/client-p384-{name}/evidence.json'
        if sha((ROOT/path).read_bytes())!=pin:raise ValueError('changed '+path)
        parents[path]=pin
    context=json.loads((ROOT/'proof/client-p384-mont-context/evidence.json').read_text())['group_fields']
    if (context['field_context_offset'],context['field_one_offset'],int(context['one_montgomery_hex'],16))!=(120,128,2**384%P):
        raise ValueError('wrong named group Montgomery basis or field context')
    affine=json.loads((ROOT/'proof/client-p384-affine/evidence.json').read_text())
    if 'P384_FIELD_INVERSE' not in affine['arithmetic']['closed_theorems'] or int(affine['arithmetic']['field_prime_hex'],16)!=P:
        raise ValueError('different field inverse theorem')
    mul=json.loads((ROOT/'proof/client-p384-point-mul/evidence.json').read_text())
    counts=sorted(set(sum(row['table_sizes']) for row in mul['table_setups'].values()))
    if counts!=[2,3,4,5,6,8,9,10,12,16]:raise ValueError('unexpected wNAF table totals')
    sym,code,table=image(args.elf);method=GROUP_METHOD
    caller=callsite(code,sym,table)
    local_checks={};full_checks={}
    for n in [0,1,*counts]:
        full_checks[str(n)]={f'{mask:x}':full(code,sym,method,table,n,mask)
                            for mask in sorted({0,(1<<n)-1,0xaaaa&((1<<n)-1),0x5555&((1<<n)-1)})}
        rows=[]
        for phase in ('prefix','reverse','final'):
            steps=[local(code,sym,method,table,n,i,z,phase,True)
                   for i in range(0 if phase=='final' else 1,n) for z in (False,True)]
            rows.append(dict(phase=phase,cuts=len(steps),instructions=sum(steps)))
        local_checks[str(n)]=rows
    failures={}
    for at,mask in ((0x3d4874,0),(0x3d4894,0),(0x3d48a8,0),(0x3d4910,0),(0x3d4a9c,2),
                    (0x3d4a70,0),(0x3cc9d8,0),(0x3d4978,0),(0x3d4998,0),(0x3d49f0,0),
                    (0x3d4a18,0),(0x3d4a2c,0),(0x3d4b68,0),(0x3d4bc8,0),(0x3d4bec,0),
                    (0x3d4c10,0),(0x3d4c34,0),(0x3ccb1c,1)):
        failures[hex(at)]=full(code,sym,method,table,2,mask,at)
    controls=[]
    for name,pc,word in (('missing_second_encode',0x3d4998,0xd503201f),
                         ('wrong_prefix_operand',0x3d4a6c,0xf9400d23),
                         ('wrong_reverse_coordinate',0x3d4a14,0xf9400d23),
                         ('cube_uses_square_twice',0x3d4bf8,0xaa1903e3),
                         ('write_y_into_x',0x3d4c1c,0xf9400b41),
                         ('wrong_affine_hint',0x3d4b70,0x5280001b)):
        changed={**code,pc:word.to_bytes(4,'little')}
        try:full(changed,sym,method,table,3,0)
        except Counterexample:controls.append(name)
        else:raise ValueError('failed mutation '+name)
    article=(HERE/'batch.ml').read_text()
    source_files=execute_article(args,article,'P384_BATCH_AFFINE_CLOSED')
    proofs=['LINKED_BATCH_REVERSE_STEP','LINKED_BATCH_ALL_RECIPROCALS','LINKED_BATCH_DOUBLE_ENCODE',
            'LINKED_BATCH_MONT_PRODUCT','LINKED_BATCH_AFFINE','LINKED_BATCH_P384_RADIX']
    sources=[*HERE.glob('*.py'),HERE/'batch.ml',HERE/'public.c',
             HERE.parent/'client-p384-order/binding.py',HERE.parent/'client-p384-order/width.py',
             HERE.parent/'client-p384/dispatch.py',HERE.parent/'client-p384/fixture.S',
             HERE.parent/'client-p384-point-mul/mulvectors.py',HERE.parent/'client-p384-point-double/algebra.py',
             ROOT/'experiments/arm64-client/profiles.json',ROOT/'experiments/static-sha256/check_primitive_vectors.py']
    return dict(schema=1,client_sha256=CLIENT,source_revision=REV,parents_sha256=parents,caller=caller,
                selected_caller_counts=counts,method_slots={str(k):v for k,v in SLOTS.items()},
                original_loop_heads=[hex(v) for v in (PREFIX,REVERSE,FINAL)],exponentiation_call='0x3cc9d8',
                encodings=['0x3d4978','0x3d4998'],complete_traces=full_checks,independent_loop_cuts=local_checks,
                independent_object_addresses=True,failure_returns=failures,semantic_controls=controls,hol={'closed':proofs,'source_files':source_files},
                original_public_vectors=vectors(args.elf,sym,args.clang,args.lld,args.qemu),
                sources_sha256={str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in sources},
                routine_sha256={n:sha(sym[n][1]) for n in (*EXEC,*LEAVES)},triton_sha256=sha(Path(triton.__file__).read_bytes()))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('elf',type=Path)
    p.add_argument('--hol',type=Path,default=os.environ.get('HOLLIGHT_DIR'),required='HOLLIGHT_DIR' not in os.environ)
    p.add_argument('--hol-fifo',type=Path);p.add_argument('--hol-include',type=Path,action='append',default=[])
    p.add_argument('--hol-shared',type=Path);p.add_argument('--clang',default='clang');p.add_argument('--lld',default='ld.lld')
    p.add_argument('--qemu',default='qemu-aarch64')
    print(json.dumps(main(p.parse_args()),indent=2,sort_keys=True))
