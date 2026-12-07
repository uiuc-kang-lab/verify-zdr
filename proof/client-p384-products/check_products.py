#!/usr/bin/env python3
"""Verify the selected ECDSA callback's ordinary scalar-product route and its two destinations."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE),str(HERE.parent/'client-p384-remainder'),str(HERE.parent/'client-p384')]
import capstone
from cryptography import x509   # Load before the historical checker adjusts its module path.
import words
import layout
import binding
import public_vectors
from vectors import historical_signatures
from dispatch import selected, static_bindings, integration, CLIENT, N
from check_primitive_vectors import build_linked_runner

PARENT=ROOT/'proof/client-p384-remainder/evidence.json'
PARENT_SHA='8d860770380acaae403a68550b21ce8e8ca3bada400b17743ece44a878f3f4f5'
SCALAR=ROOT/'proof/client-p384/scalar-evidence.json'
FUNCS=('BN_mod_mul','BN_mul','bn_mul_fixed_top','bn_mul_normal','bn_mul_words','bn_mul_add_words','bn_correct_top',
       'BN_div','bn_div_fixed_top','BN_CTX_start','BN_CTX_get','BN_CTX_end','bn_wexpand','BN_zero_ex','BN_is_zero',
       'BN_nnmod','ossl_ecdsa_simple_verify_sig','EC_POINT_new','EC_POINT_mul','EC_GROUP_new_by_curve_name',
       'EC_GROUP_get0_order','EC_GROUP_free','BN_CTX_new','BN_CTX_free','BN_bin2bn','BN_bn2binpad','BN_is_negative',
       'BN_free','read','write','__libc_start_main')

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def require(test,message):
    if not test:raise ValueError(message)
def checked(path,want):require(sha(path)==want,'incompatible '+str(path))

def linked(elf):
    data,_,images=selected(elf);static_bindings(data,images)
    symbols=integration.native.elf.machine.symbols(data)[0]
    decoder=capstone.Cs(capstone.CS_ARCH_ARM64,capstone.CS_MODE_ARM)
    entries={};code={}
    for name in FUNCS:
        [s]=[row for row in symbols if row['symbol']==name]
        pc,sz=s['address'],s['size']
        raw=integration.native.elf._linked_data(data,pc,sz,5)
        entries[name]={'symbol':name,'pc':hex(pc),'bytes':sz,'sha256':hashlib.sha256(raw).hexdigest(),
                       'aliases':[v['symbol'] for v in symbols if v['address']==pc and v['symbol']!=name]}
        for ins in decoder.disasm(raw,pc):code[ins.address]=(ins.mnemonic,ins.op_str)
    return entries,code

def verify(args):
    require(__debug__,'normal Python assertion checking is required')
    checked(PARENT,PARENT_SHA)
    parent=json.loads(PARENT.read_text());checked(SCALAR,parent['parent_scalar_evidence_sha256'])
    previous=json.loads(SCALAR.read_text())
    for name,h in (previous['inputs']|parent['inputs']).items():checked(ROOT/name,h)
    checked(args.solver,parent['solver_sha256']);checked(args.elf,CLIENT)
    checked(Path(capstone._cs._name),parent['decoder_library_sha256'])
    require(capstone.__version__=='5.0.6','decoder version differs')
    native_tools={k:sha(Path(shutil.which(str(v)) or v)) for k,v in [('clang',args.clang),('lld',args.lld),('qemu',args.qemu)]}
    require(native_tools==parent['native_tool_sha256'],'native tool selection differs')
    entries,code=linked(args.elf)
    for n in ('BN_nnmod','BN_div','bn_div_fixed_top','bn_correct_top','bn_mul_words','BN_is_zero'):
        rec=entries[n]
        require([rec['pc'],rec['bytes'],rec['sha256']]==parent['linked_symbol_bytes'][n], 'reduction subcut differs')
    pcs={k:int(v['pc'],16) for k,v in entries.items()}
    callback=binding.callback(code,entries)
    binding.narrow(args.solver,code,entries,N)
    binding.algebra(args.solver)
    output_classes=binding.overwritten_destination(args.solver,args.elf)
    coverage={}
    for add,name in [(False,'bn_mul_words'),(True,'bn_mul_add_words')]:
        coverage[name]=[]
        for n in range(1,7):
            touched=words.row(args.solver,code,pcs[name],n,add)
            words.polynomial(args.solver,n,add)
            coverage[name].append(touched)
    normalization=layout.normalize(args.solver,code,pcs['bn_correct_top'])
    routes=0
    for a in range(7):
        for w in range(7):
            for alias in (False,True):
                layout.layout(args.solver,code,entries,N,a,w,alias);routes+=1
    # Counterclaims change the specification/checker's interpretation only.
    words.row(args.solver,code,pcs['bn_mul_words'],3,False,wrong=True)
    words.row(args.solver,code,pcs['bn_mul_add_words'],2,True,wrong=True)
    layout.layout(args.solver,code,entries,N,3,3,True,wrong=True)
    try:binding.callback(code,entries,wrong=True)
    except ValueError as error:
        require(str(error)=='point multiplication scalar slots differ','unexpected scalar-slot control')
    else:raise ValueError('reversed point multiplication slots accepted')
    native=public_vectors.run(args.elf,entries,N,historical_signatures(),args.clang,args.lld,args.qemu,args.tmpdir,
                              build_linked_runner,CLIENT,HERE)
    inputs=[*sorted(HERE.glob('*.py')),HERE/'public.c',ROOT/'tee/boundary/src/p384_signature.rs',
            ROOT/'tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin']
    return {'schema':1,'source_revision':parent['source_revision'],'client_sha256':CLIENT,
            'parents_sha256':{str(p.relative_to(ROOT)):sha(p) for p in (PARENT,SCALAR)},
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in inputs},
            'solver_sha256':sha(args.solver),'decoder_version':capstone.__version__,
            'decoder_library_sha256':parent['decoder_library_sha256'],'native_tool_sha256':native_tools,
            'callback_modular_product_calls':callback,'arithmetic_path':[
                'BN_mod_mul','BN_mul','bn_mul_fixed_top','bn_mul_normal','bn_mul_words/bn_mul_add_words',
                'bn_correct_top','BN_div','bn_div_fixed_top'],
            'slot_products':{'first':'BE48(digest) * inverse','second':'r * inverse, stored back into inverse slot'},
            'separate_output_old_value_unread_classes':output_classes,'abstract_word_product_substitution_checks':2,'all_unsigned_384_euclidean_remainder_checks':1,
            'division_abi':['null quotient','requested output','distinct normalized product','original order','same context'],
            'exact_product_limb_limit':12,'fully_composed_reduction_product_limit_exclusive':str(1<<384),
            'remainder_above_limit':'bn_div_fixed_top must return success and write a six-limb nonnegative Euclidean remainder before caller normalization',
            'leaf_instruction_addresses_per_width':coverage,'universal_word_queries':12,'integer_row_reconstruction_queries':12,
            'normalization_shape_queries':normalization,'width_and_alias_routes':routes,'native':native,
            'rejected_counterclaims':['increase_product_carry','increase_accumulating_carry','reverse_weighted_rows',
                                      'swap_EC_POINT_mul_scalar_slots','truncate_product_to_384_bits_before_reduction'],
            'linked_symbols':{n:[v['pc'],v['bytes'],v['sha256']] for n,v in entries.items()}}

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('elf',type=Path)
    cli.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3')
    for name in ('clang','lld','qemu'):cli.add_argument('--'+name,type=Path,required=True)
    cli.add_argument('--tmpdir',type=Path,default=None)
    print(json.dumps(verify(cli.parse_args()),sort_keys=True,indent=2))
