#!/usr/bin/env python3
"""Certify canonical field shifts in the pinned ARM64 point methods."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys
import tempfile

import triton
import shift
import algebra
from field_vectors import observed
from subtract import Counterexample

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'client-p384'))
from dispatch import CLIENT,REV,P,selected,integration
from check_primitive_vectors import build_linked_runner

PARENTS={'client-p384-field-sub':'6ad27745e93e8488d4852e58e7044d3af7193bbec6492a215d8e7049164df1dc',
         'client-p384-products':'00082bc1a42eea3adf00b4a12cac4eb3fb93ebed12aea43c8f47a5705daeb8d9',
         'client-p384-scalar-flags':'8c49853348dfb5b71332ddc14085a25f15558457ec659f015de8782bafa7d830',
         'client-p384-point-add':'4b568c77d9e6d40ef81f227e4187cad35572ddf5124f479c2cb8b6be7057909e',
         'client-p384-point-double':'2225ad9eaf1e1999411531f838cc33c9ee63c7ed702d7d61c874e2128259f7af',
         'client-p384-mont-context':'1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5'}
CALLS={'ossl_ec_GFp_simple_add':{0x3d3c50:1},'ossl_ec_GFp_simple_dbl':{
    0x3d3e38:1,0x3d3f0c:1,0x3d3f48:1,0x3d3ff0:1,0x3d4040:2,0x3d4054:1,0x3d40b4:3}}
ALL=('BN_mod_lshift1_quick','BN_mod_lshift_quick','BN_lshift1','BN_lshift','bn_lshift_fixed_top',
     'BN_copy','BN_num_bits','BN_cmp','BN_ucmp','BN_sub','BN_usub','bn_sub_words','bn_correct_top',
     'bn_expand2','bn_wexpand','memcpy','BN_new','BN_free','read','write','BN_bn2binpad','BN_bin2bn',
     '__libc_start_main',*CALLS)


def sha(path):return sha256(Path(path).read_bytes()).hexdigest()


def require(condition,message):
    if not condition:raise ValueError(message)


def deps(args):
    docs={}
    for name,want in PARENTS.items():
        p=HERE.parent/name/'evidence.json';require(sha(p)==want,f'changed parent {name}')
        docs[name]=json.loads(p.read_text())
        require(docs[name]['client_sha256']==CLIENT,'different selected artifact')
    toolpaths={'triton':Path(triton.__file__).resolve(),'z3':Path(shutil.which(str(args.solver)))}
    toolpaths.update({n:Path(shutil.which(str(getattr(args,n)))) for n in ('clang','lld','qemu')})
    for p in toolpaths['triton'].with_name('triton_library.libs').iterdir():
        if p.is_file():toolpaths[p.name]=p
    tools={n:sha(p) for n,p in toolpaths.items()}
    want=docs['client-p384-field-sub']['tools_sha256']
    require(tools=={n:v for n,v in want.items() if n not in ('verus','rust_verify','vstd.vir')},'different solver or native tools')
    return docs,tools


def bind(image,docs):
    entries={}
    for r in integration.native.elf._symbol_locations(image):
        n=r['symbol']
        if n not in ALL:continue
        a=r['address'];size=r['size'];code=integration.native.elf._linked_data(image,a,size,5)
        entries[n]={'pc':hex(a),'bytes':size,'symbol':n,'sha256':sha256(code).hexdigest()}
    require(set(entries)==set(ALL),'missing linked body')
    for n in ('BN_sub','BN_ucmp','BN_usub','bn_sub_words','bn_wexpand'):
        require(entries[n]['sha256']==docs['client-p384-field-sub']['linked_symbols'][n]['sha256'],'different subtraction')
    require(entries['BN_num_bits']['sha256']==docs['client-p384-scalar-flags']['linked_symbols']['BN_num_bits']['sha256'],
            'different bit-count body')
    require(entries['bn_correct_top']['sha256']==docs['client-p384-products']['linked_symbols']['bn_correct_top'][2],
            'different normalization body')
    fn=docs['client-p384-mont-context']['group_fields']
    require(fn['a_is_minus3']==1 and fn['a_is_minus3_offset']==112,'missing selected coefficient flag')
    for name,sites in CALLS.items():
        pack=docs['client-p384-point-'+('add' if name.endswith('add') else 'double')]
        hashes=pack['routine_sha256']
        for target in [name,'BN_mod_lshift1_quick']+(['BN_mod_lshift_quick'] if name.endswith('dbl') else []):
            require(hashes[target]==entries[target]['sha256'],'wrong point caller boundary')
        a=int(entries[name]['pc'],16);raw=integration.native.elf._linked_data(image,a,entries[name]['bytes'],5)
        found={}
        for i in range(0,len(raw),4):
            op=int.from_bytes(raw[i:i+4],'little')
            if op>>26!=0x25:continue
            dest=a+i+4*(((op&0x3ffffff)^0x2000000)-0x2000000)
            if dest==shift.QUICK1:found[a+i]=1
            if dest==shift.QUICK:
                imm=int.from_bytes(raw[i-8:i-4],'little')
                require(imm&0xffe0001f==0x52800002,'wrong W2 immediate at shift call')
                found[a+i]=(imm>>5)&0xffff
        require(found==sites,'incorrect call sites or shift counts')
    return entries


def formal(image):
    stages={}
    def group(name,fn,args):
        rows={}
        for values in args:
            count=fn(image,*values)
            rows['/'.join(str(a) for a in values)]=count
        stages[name]=rows
    group('one_bit_words',shift.shift_body,[(n,1,a,True) for n in range(7) for a in (False,True)])
    group('general_shift_words',shift.shift_body,[(n,k,True,False) for n in range(7) for k in (1,2,3)])
    group('failed_word_expansion',shift.shift_body,[(6,k,a,one,True) for k,a,one in ((1,False,True),(1,True,True),(3,True,False))])
    comparisons=[(n,-1,-1 if n<6 else 1) for n in [0,1,2,3,4,5,7]]+[(6,-1,0)]
    for j in range(6):
        limb=P>>(64*j)&(shift.B-1)
        comparisons.extend((6,j,r) for r in (-1,1) if 0<=limb+r<shift.B)
    group('signed_comparison_with_prime',shift.compare,comparisons)
    corr=[(n,t,f) for n,ts in ((6,(1,2,3)),(7,(3,4,5,6))) for t in ts for f in (0,4)]
    group('in_place_ordered_subtraction',shift.correction,corr)
    copy=[(f,n,e) for f in (0,4) for n in (False,True) for e in (False,True) if f or n or not e]
    group('public_copy',shift.copied,copy+[(*vs,True) for vs in copy if vs[2]])
    group('single_wrapper',shift.one_wrapper,[(r,a) for r in (-1,1) for a in (False,True)]+[(-1,a,'shift') for a in (False,True)])
    group('adaptive_entry',shift.general_prefix,[(a,k) for a in (False,True) for k in (2,3)]+[(False,3,True)])
    choices=[(n,g,r) for n in (1,2,3) for g in range(n+1) for r in (-1,1) if g or r==1]
    group('adaptive_step',shift.iteration,choices+[(n,g,r,'shift') for n,g,r in choices if r==1]+
          [(n,g,r,'sub') for n,g,r in choices if r==1])
    return stages


def controls(image):
    # Each modified native instruction is confined to this local instruction map.
    tests=[
        ('wrong-carry-shift',0x3ad470,0xd37ffd8b,0xd37efd8b,shift.shift_body,(4,1,True,True)),
        ('drop-seventh-word',0x3ad488,0xf900010b,0xf900011f,shift.shift_body,(6,1,False,True)),
        ('omit-high-borrow',0x3a0ae8,0xcb00016b,0xaa0b03eb,shift.correction,(7,4,0)),
        ('omit-copied-top',0x3a6814,0xb9000a68,0xb9000a7f,shift.copied,(4,True,False)),
        ('advance-by-two-after-single',0x3a81e4,0x510006b5,0x51000ab5,shift.iteration,(3,0,1)),
        ('wrong-subtraction-modulus',0x3a813c,0xaa1303e2,0xaa1403e2,shift.one_wrapper,(1,False))]
    statuses={}
    for name,pc,original,replacement,fn,args in tests:
        s=shift.Slice(image,pc);raw=s.static(pc,4,5);op=int.from_bytes(raw,'little')
        require(original==op,f'{name} original {op:#x}')
        base,_,off,_,_=next(r for r in s.segments if r[0]<=pc<r[0]+r[3] and r[-1]==5)
        pos=off+pc-base;changed=bytearray(image);changed[pos:pos+4]=replacement.to_bytes(4,'little')
        try:fn(bytes(changed),*args)
        except Counterexample as err:
            require('witness mismatch' in str(err) or 'solver status' in str(err),'unexpected mutation rejection')
            statuses[name]='rejected incorrect transfer'
        else:raise ValueError('incorrect transfer accepted: '+name)
    return statuses


def run(args):
    docs,tools=deps(args);image,_,_=selected(args.elf);entries=bind(image,docs)
    stages=formal(image);neg=controls(image)
    local=algebra.local(args.solver);global_=algebra.schedules(args.solver)
    vectors=observed(args,entries,CLIENT,build_linked_runner)
    dependencies=[*sorted(HERE.glob('*.py')),HERE/'public.c',HERE/'README.md',HERE.parent/'client-p384-field-sub/subtract.py',
                  HERE.parent/'client-p384-field-add/native.py',HERE.parent/'client-cose-signature/machine.py',
                  HERE.parent/'nsm-issuer/response_loops.py',HERE.parent/'nsm-issuer/request_execution.py',HERE.parent/'client-p384/fixture.S',
                  HERE.parent/'client-p384/dispatch.py',ROOT/'experiments/static-sha256/check_primitive_vectors.py']
    return {'schema':1,'source_revision':REV,'client_sha256':CLIENT,'field_prime_hex':format(P,'x'),
            'parents_sha256':{f'proof/{n}/evidence.json':v for n,v in PARENTS.items()},
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in dependencies},
            'tools_sha256':tools,'linked_symbols':entries,'dual_solver_conditions':stages,
            'native_classes':sum(len(v) for v in stages.values()),
            'native_claims_per_solver':sum(sum(v.values()) for v in stages.values()),
            'arithmetic_unsat_checks':{'reachable_local_classes':local,'finite_compositions':global_},
            'point_call_sites':{name:{hex(pc):k for pc,k in sites.items()} for name,sites in CALLS.items()},
            'excluded_named_group_site':'0x3d3f48','adaptive_call_layouts':{'0x3d4040':'in-place, shift 2','0x3d40b4':'distinct, shift 3'},
            'semantic_controls':neg,'native_vectors':vectors,
            'scope':'all normalized nonnegative residues below p, ordinary valid storage, source-preserving successful expansions and memcpy; both flag-4 states; ABI-aligned disjoint buffers or documented exact aliases'}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('elf',type=Path);p.add_argument('--solver',default='z3')
    p.add_argument('--clang',default='clang');p.add_argument('--lld',default='ld.lld');p.add_argument('--qemu',default='qemu-aarch64')
    p.add_argument('--tmpdir',default=tempfile.gettempdir())
    print(json.dumps(run(p.parse_args()),indent=2,sort_keys=True))
