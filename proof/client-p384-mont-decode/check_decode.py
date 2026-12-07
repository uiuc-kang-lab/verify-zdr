#!/usr/bin/env python3
"""Prove the selected native Montgomery word decoder and replay the unmodified arithmetic fixtures."""
import argparse
import json
import shutil
import sys
from pathlib import Path
from unittest.mock import patch
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE),str(HERE.parent/'client-p384-mont-product')]
import check_mont_product as mont
import decode_paths as paths
import decode_math as math
import decode_vectors as vectors
from decode_machine import B,R,OD,WD,EXIT,Value,constant
from layout import require,abi,initialize
from words import WordMachine,row,polynomial,A,D
base=mont.base
PARENT=HERE.parent/'client-p384-mont-product/evidence.json'
PIN='d429f2a9ee1c44358ceb8289d22fceab5e8947ab767f852f69a14e79f4916d6e'
SYMBOLS=tuple(dict.fromkeys(('bn_sub_words','bn_mul_add_words','bn_correct_top','BN_CTX_start','BN_CTX_get',
                             'BN_CTX_end','BN_copy','memcpy','bn_expand2',*vectors.NAMES)))

def helper_frame(code,pc):
    m=WordMachine(code);initialize(m)
    for r,v in (('x0',D),('x1',A),('w2',6)):m.set(r,v)
    m.put('x3',Value(9,64,'factor'))
    for i in range(6):
        m.mem[A+8*i]=Value(i+3,64,f'a{i}');m.mem[D+8*i]=Value(9,64,f'd{i}');m.parts[i]=Value(9*(i+3),128,f'p{i}')
    m.readonly=[(A,A+48)];m.writable=[(D,D+48)];m.run(pc,EXIT);abi(m)
    require(m.writes==[(D+i*8,64) for i in range(6)] and not m.guards,'helper store frame')

def verify(args):
    require(__debug__,'Python assertion checking required')
    base.checked(PARENT,PIN);parent=json.loads(PARENT.read_text())
    for name,h in parent['inputs_sha256'].items():base.checked(ROOT/name,h)
    base.checked(mont.PARENT,mont.PARENT_SHA);pp=json.loads(mont.PARENT.read_text())
    for name,h in (pp['parents_sha256']|pp['inputs_sha256']).items():base.checked(ROOT/name,h)
    for rec in (base.PARENT,base.SCALAR):
        for name,h in json.loads(rec.read_text())['inputs'].items():base.checked(ROOT/name,h)
    base.checked(args.elf,mont.CLIENT);base.checked(args.solver,parent['solver_sha256'])
    base.checked(Path(base.capstone._cs._name),parent['decoder_library_sha256'])
    require(base.capstone.__version__==pp['decoder_version'],'decoder version')
    for name in ('qemu','lld','clang'):
        cmd=getattr(args,name);base.checked(Path(shutil.which(str(cmd)) or cmd),parent['native_tool_sha256'][name])
    with patch.object(base,'FUNCS',SYMBOLS):entries,code=base.linked(args.elf)
    pcs={name:int(e['pc'],16) for name,e in entries.items()}
    literal=base.integration.native.elf._linked_data(args.elf.read_bytes(),0x22dd60,8,4)
    require(literal==bytes.fromhex('0000000001000000'),'entry padding literal')
    for n,e in entries.items():
        footprint=[e['pc'],e['bytes'],e['sha256']]
        if n in parent['linked_symbols']:require(parent['linked_symbols'][n]==footprint,'Montgomery parent binding')
        if n in pp['linked_symbols']:require(pp['linked_symbols'][n]==footprint,'word product parent binding')
    base.binding.algebra(args.solver);row(args.solver,code,pcs['bn_mul_add_words'],6,True)
    polynomial(args.solver,6,True);helper_frame(code,pcs['bn_mul_add_words'])
    copies=sum(paths.copy(args.solver,code,pcs,top,flag,expand) for top in range(13) for flag in (False,True) for expand in (False,True))
    normal=base.layout.normalize(args.solver,code,pcs['bn_correct_top'])
    profiles={}
    for name,m in mont.MODULI.items():
        ni=(-pow(m,-1,B))%B
        require(int(parent['parameters'][name]['n0'],16)==ni and int(parent['parameters'][name]['modulus'],16)==m,'numeric context')
        for top in range(13):paths.prologue(args.solver,code,pcs,m,top,int.from_bytes(literal,'little'))
        paths.prologue(args.solver,code,pcs,m,6,int.from_bytes(literal,'little'),fail=True)
        paths.prologue(args.solver,code,pcs,m,5,int.from_bytes(literal,'little'),wrong=True)
        for j in range(6):
            paths.row(args.solver,code,pcs,m,j);math.local(args.solver,m,j)
        math.physical_composition(args.solver,m);math.global_result(args.solver,m);paths.subtract(args.solver,code,pcs,m)
        for place in (OD,WD-0x1000):
            for pair in ((0,0),(0,1),(1,1)):paths.tail(args.solver,code,pcs,m,*pair,place)
        paths.tail(args.solver,code,pcs,m,0,1,OD,fail=True)
        paths.tail(args.solver,code,pcs,m,1,1,OD,wrong=True)
        paths.row(args.solver,code,pcs,m,5,wrong=True)
        x=m*(R+1);require(x<R*R and (x+m*(R-1))//R==2*m and (x*pow(R,-1,m))%m==0,'missing strict bound witness')
        profiles[name]={'modulus':hex(m),'n0':hex(ni),'canonical_input_limit_exclusive':hex(m*R),'uncanonical_witness_input':hex(x),
                         'uncanonical_witness_raw_result':hex(m),'uncanonical_witness_euclidean_result':'0x0'}
    for entry in ('bn_from_mont_fixed_top','BN_from_montgomery'):
        for alias in (False,True):
            for outcome in ('success','get','copy','reduce'):paths.wrapper(code,pcs,entry,alias,outcome)
    native=vectors.run(args,entries,mont.MODULI,list(base.historical_signatures()),base.build_linked_runner,mont.CLIENT,HERE)
    inp=[*sorted(HERE.glob('*.py')),HERE/'public.c']
    return {'schema':1,'client_sha256':mont.CLIENT,'source_revision':parent['source_revision'],'parent_mont_product_sha256':PIN,
            'inputs_sha256':{str(p.relative_to(ROOT)):base.sha(p) for p in inp},'parameters':profiles,
            'linked_symbols':{n:[e['pc'],e['bytes'],e['sha256']] for n,e in entries.items()},
            'copy_capacity_and_flag_shapes':copies,'input_top_shapes_each_modulus':13,'exact_updates_each_modulus':6,
            'valid_final_carry_borrow_pairs':[[0,0],[0,1],[1,1]],'output_before_or_after_scratch':True,
            'wrapper_status_and_alias_shapes':16,'normalization_shape_queries':normal,'entry_padding_load':literal.hex(),
            'native':native,'rejected_counterclaims':['retain_first_padding_word','drop_final_row_carry','reverse_high_candidate_selection',
                  'all_twelve_word_inputs_return_canonical_residue'],'native_tool_sha256':parent['native_tool_sha256'],
            'solver_sha256':parent['solver_sha256'],'decoder_library_sha256':parent['decoder_library_sha256']}

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('elf',type=Path)
    cli.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3')
    for n in ('clang','lld','qemu'):cli.add_argument('--'+n,type=Path,required=True)
    cli.add_argument('--tmpdir',type=Path)
    print(json.dumps(verify(cli.parse_args()),sort_keys=True,indent=2))
