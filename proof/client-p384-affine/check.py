#!/usr/bin/env python3
"""Replay the selected ARM64 P-384 affine-X route and its field algebra."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'client-p384-order'))
sys.path.insert(0,str(HERE.parent/'client-p384'))
from dispatch import CLIENT, REV, GROUP_METHOD, selected, integration, relro, static_bindings
from vectors_affine import vectors, NAMES
from native import CASES, EXEC, EXTERNAL, predicates, run_path
from width import Counterexample
from check_rng import bl, words
from algebra import build
import triton

PARENTS={'proof/client-p384/evidence.json':'5e80a11baabbb056bf52e6f70b2847af2efee412ff97b9c0c387655a2b86228b',
         'proof/client-p384/scalar-evidence.json':'5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998',
         'proof/client-p384-order/evidence.json':'155e81afa8796e3cc5410f3ca2d7dd6985ec4d0ba5eb7dce312ca79b80a67882'}
SLOTS={128:'ossl_ec_GFp_simple_point_get_affine_coordinates',184:'ossl_ec_GFp_simple_is_at_infinity',
       248:'ossl_ec_GFp_mont_field_mul',272:'ossl_ec_GFp_mont_field_inv',280:'ossl_ec_GFp_mont_field_encode',
       288:'ossl_ec_GFp_mont_field_decode'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


SETUP=('BN_MONT_CTX_set','BN_MONT_CTX_copy','BN_copy','BN_num_bits','ossl_ec_GFp_mont_group_set_curve',
       'ossl_ec_GFp_mont_group_copy','ossl_ec_GFp_simple_group_set_curve','ossl_ec_GFp_simple_group_copy')

def field_context(sym):
    set_curve=sym['ossl_ec_GFp_mont_group_set_curve']
    words(set_curve,0x3cc72c,'aa0103f9')
    words(set_curve,0x3cc76c,'aa1403e0 aa1903e1 aa1803e2')
    bl(set_curve,0x3cc778,sym['BN_MONT_CTX_set'][0])
    words(set_curve,0x3cc7ac,'aa1503e0 aa1903e1 aa1703e2 aa1603e3 aa1803e4 a907eeb4')
    bl(set_curve,0x3cc7c4,sym['ossl_ec_GFp_simple_group_set_curve'][0])
    words(sym['ossl_ec_GFp_simple_group_set_curve'],0x3d2eb0,'f94022a0 aa1703e1')
    bl(sym['ossl_ec_GFp_simple_group_set_curve'],0x3d2eb8,sym['BN_copy'][0])
    setup=sym['BN_MONT_CTX_set']
    words(setup,0x3a8894,'91006280 aa1603e1')
    bl(setup,0x3a889c,sym['BN_copy'][0])
    bl(setup,0x3a8900,sym['BN_num_bits'][0])
    words(setup,0x3a8904,'3100fc08 1101f809 aa1403e0 1a88b128 121a6508 b9005a88')
    duplicate=sym['ossl_ec_GFp_mont_group_copy']
    bl(duplicate,0x3cc69c,sym['ossl_ec_GFp_simple_group_copy'][0])
    words(duplicate,0x3cc6b0,'f9003e60 b40001e0 f9403e81')
    bl(duplicate,0x3cc6bc,sym['BN_MONT_CTX_copy'][0])
    words(sym['ossl_ec_GFp_simple_group_copy'],0x3d2db4,'f9402000 f9402021')
    bl(sym['ossl_ec_GFp_simple_group_copy'],0x3d2dbc,sym['BN_copy'][0])
    copy=sym['BN_MONT_CTX_copy']
    words(copy,0x3a8ab8,'91006260 91006281')
    bl(copy,0x3a8ac0,sym['BN_copy'][0])
    words(copy,0x3a8ad8,'f9402688 b9405a89 f9002668 f9402a88 b9005a69')
    return dict(group_modulus_offset=64,group_montgomery_offset=120,mont_modulus_offset=24,
                mont_radix_bits_offset=88,expected_bits=384,setup_call='0x3cc778',duplicate_call='0x3cc6bc')

def image(elf):
    data,_,sym=selected(elf)
    static_bindings(data,sym)
    symbols,_=integration.native.elf.machine.symbols(data)
    for name in set((*EXEC,*EXTERNAL,*NAMES,*SLOTS.values(),*SETUP))-sym.keys():
        row,=[s for s in symbols if s['symbol']==name]
        addr=row['address'];sym[name]=(addr,integration.native.elf._linked_data(data,addr,row['size'],5))
    table=relro(data,GROUP_METHOD,296)
    for off,name in SLOTS.items():
        if struct.unpack_from('<Q',table,off)[0]!=sym[name][0]:raise ValueError('changed affine method table')
    code={addr+i:b[i:i+4] for n in EXEC for addr,b in [sym[n]] for i in range(0,len(b),4)}
    return sym,code,table


def native_results(sym,code,table):
    paths={k:run_path(code,sym,GROUP_METHOD,table,k) for k in CASES}
    controls=[]
    for label,case,site,op in (
      ('caller_supplies_y','unit_z',0x3cbc98,0xaa0203e3),
      ('fast_path_loads_y','unit_z',0x3d3630,0xf9400ec2),
      ('general_path_loads_y','general_z',0x3d373c,0xf9400ec2),
      ('inverse_subtracts_one','general_z',0x3cc99c,0x52800021),
      ('callback_reduces_wrong_buffer','general_z',0x3cbca8,0xf94003e1)):
        mutated=dict(code);mutated[site]=op.to_bytes(4,'little')
        try:run_path(mutated,sym,GROUP_METHOD,table,case)
        except Counterexample:controls.append(label)
        else:raise ValueError('semantic control was accepted')
    return paths,controls


def run(args):
    if any(digest((ROOT/p).read_bytes())!=h for p,h in PARENTS.items()):
        raise ValueError('wrong native predecessor')
    sym,code,table=image(args.elf)
    paths,controls=native_results(sym,code,table)
    with tempfile.TemporaryDirectory() as tmp:
        hol_results=build(args.hol.resolve(),Path(tmp),HERE/'affine.ml')
    sources=(*sorted(HERE.glob('*.py')),HERE/'affine.ml',HERE/'public.c',HERE.parent/'client-p384/dispatch.py',
             HERE.parent/'client-p384-order/binding.py',HERE.parent/'client-p384-order/width.py',
             HERE.parent/'client-p384/fixture.S',ROOT/'experiments/static-sha256/check_primitive_vectors.py')
    return dict(schema=1,client_sha256=CLIENT,revision=REV,parents_sha256=PARENTS,
                ec_method=hex(GROUP_METHOD),field_context=field_context(sym),slots={str(off):name for off,name in SLOTS.items()},
                native_predicates=predicates(code,sym),native_paths=paths,semantic_controls=controls,
                arithmetic=hol_results,public_vectors=vectors(args.elf,sym,args.clang,args.lld,args.qemu),
                routine_sha256={n:digest(sym[n][1]) for n in (*EXEC,*EXTERNAL,*SETUP)},
                sources_sha256={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources},
                triton_sha256=digest(Path(triton.__file__).read_bytes()))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('elf',type=Path);p.add_argument('--hol',type=Path,default=os.environ.get('HOLLIGHT_DIR'),required='HOLLIGHT_DIR' not in os.environ)
    p.add_argument('--clang',default='clang');p.add_argument('--lld',default='ld.lld')
    p.add_argument('--qemu',default='qemu-aarch64')
    print(json.dumps(run(p.parse_args()),indent=2,sort_keys=True))
