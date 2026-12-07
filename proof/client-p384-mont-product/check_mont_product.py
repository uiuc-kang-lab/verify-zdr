#!/usr/bin/env python3
"""Reproduce the pinned scalar six-word Montgomery product proof and public ARM64 fixture."""
import argparse
import json
import shutil
import sys
from pathlib import Path
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE),str(HERE.parent/'client-p384-products')]
import check_products as base
import mont_trace as trace
import mont_algebra as math
import mont_wrapper as wrap
import mont_vectors as vectors
from words import solve
from layout import normalize
from dispatch import N,P,CLIENT

PARENT=HERE.parent/'client-p384-products/evidence.json'
PARENT_SHA='00082bc1a42eea3adf00b4a12cac4eb3fb93ebed12aea43c8f47a5705daeb8d9'
SYMBOLS=tuple(dict.fromkeys(('bn_mul_mont_fixed_top','BN_to_montgomery','bn_from_mont_fixed_top','bn_from_montgomery_word','bn_wexpand','bn_correct_top',*vectors.NAMES)))
MODULI={'order':N,'field':P}

def verify(args):
    base.require(__debug__,'Python assertion checking required')
    base.checked(PARENT,PARENT_SHA);parent=json.loads(PARENT.read_text())
    for name,h in (parent['parents_sha256']|parent['inputs_sha256']).items():base.checked(ROOT/name,h)
    narrow=json.loads(base.PARENT.read_text())
    for name,h in narrow['inputs'].items():base.checked(ROOT/name,h)
    for name,h in json.loads(base.SCALAR.read_text())['inputs'].items():base.checked(ROOT/name,h)
    base.checked(args.elf,CLIENT);base.checked(args.solver,parent['solver_sha256'])
    base.checked(Path(base.capstone._cs._name),parent['decoder_library_sha256'])
    base.require(base.capstone.__version__==parent['decoder_version'],'decoder differs')
    for tool in ('clang','lld','qemu'):
        base.checked(Path(shutil.which(str(getattr(args,tool))) or getattr(args,tool)),parent['native_tool_sha256'][tool])
    with patch.object(base,'FUNCS',SYMBOLS):entries,code=base.linked(args.elf)
    pcs={n:int(s['pc'],16) for n,s in entries.items()}
    base.require(pcs['bn_mul_mont']==trace.FIRST,'selected scalar symbol moved')
    wrap.conversion_dispatch(code,pcs)
    base.binding.algebra(args.solver)
    params={}
    for name,m in MODULI.items():
        low_inverse=(-pow(m,-1,trace.B))%trace.B
        math.cancel(args.solver,m,low_inverse)
        rinv=math.composition(args.solver,m);rr=math.handoffs(args.solver,m)
        params[name]={'modulus':hex(m),'n0':hex(low_inverse),'rr':hex(rr),'radix_inverse':hex(rinv)}
    addresses=set()
    for alias in wrap.SHAPES:
        for j in range(6):
            machine,goal=trace.iteration(code,j,alias);addresses.update(machine.touched)
            solve(args.solver,'QF_LIA',machine.decl,machine.facts,goal)
        for m in MODULI.values():
            machine,goal=trace.selection(code,m,alias);addresses.update(machine.touched)
            solve(args.solver,'QF_LIA',machine.decl,machine.facts,goal)
        for entry in ('bn_mul_mont_fixed_top','BN_mod_mul_montgomery'):wrap.wrapper(code,pcs,alias,entry)
        wrap.wrapper(code,pcs,alias,'bn_mul_mont_fixed_top',expand=False)
    for ma in range(7):
        for mb in range(7):
            if (ma,mb)!=(6,6):wrap.wrapper(code,pcs,'disjoint','bn_mul_mont_fixed_top',ma,mb)
    classes=normalize(args.solver,code,pcs['bn_correct_top'])
    # False row interpretations are refuted using the same native constraints.
    machine,goal=trace.iteration(code,4,'right')
    base.require('redh4' in goal and 'old6' in goal,'counterclaim replacements failed')
    for word in ('redh4','old6'):
        solve(args.solver,'QF_LIA',machine.decl,machine.facts,goal.replace(word,'0'),'sat')
    for name,m in MODULI.items():
        machine,goal=trace.selection(code,m,'left')
        base.require('(ite (<' in goal,'unexpected selection goal')
        solve(args.solver,'QF_LIA',machine.decl,machine.facts,goal.replace('(ite (<','(ite (>='),'sat')
        bad=int(params[name]['n0'],16)^1
        try:math.cancel(args.solver,m,bad)
        except ValueError as exc:base.require(str(exc)=='invalid negative inverse word','incorrect rejection')
        else:raise ValueError('wrong Montgomery inverse admitted')
        base.require((1+(bad*m))%trace.B!=0 and pow(trace.R,-1,m)!=1,'missing public counterexample')
    history=list(base.historical_signatures())
    native=vectors.run(args,entries,MODULI,history,base.build_linked_runner,CLIENT,HERE)
    inputs=[*sorted(HERE.glob('*.py')),HERE/'public.c']
    return {'schema':1,'client_sha256':CLIENT,'parent_products_sha256':PARENT_SHA,
            'source_revision':parent['source_revision'],'inputs_sha256':{str(p.relative_to(ROOT)):base.sha(p) for p in inputs},
            'solver_sha256':parent['solver_sha256'],'decoder_library_sha256':parent['decoder_library_sha256'],
            'native_tool_sha256':parent['native_tool_sha256'],'parameters':params,
            'linked_symbols':{n:[v['pc'],v['bytes'],v['sha256']] for n,v in entries.items()},
            'selected_scalar_path_distinct_instructions':len(addresses),'radix':hex(trace.R),'machine_rows':30,
            'final_selects':10,'wrapper_success_abis':10,'failed_expansions_fixed_top':5,
            'short_top_fallback_dispatch_classes':48,'normalization_shape_queries':classes,
            'checked_forward_conversion_adapters':2,'distinct_reverse_conversion_word_target':hex(pcs['bn_from_montgomery_word']),
            'rejected_counterclaims':['omit_index_4_high_reduction_product','discard_incoming_seventh_limb',
                 'reverse_final_select_order_and_field','flip_negative_inverse_low_word_order_and_field',
                 'ordinary_unscaled_product_order_and_field'],'native':native}

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('elf',type=Path)
    cli.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3')
    for n in ('clang','lld','qemu'):cli.add_argument('--'+n,type=Path,required=True)
    cli.add_argument('--tmpdir',type=Path)
    print(json.dumps(verify(cli.parse_args()),sort_keys=True,indent=2))
