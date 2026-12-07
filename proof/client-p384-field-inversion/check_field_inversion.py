#!/usr/bin/env python3
"""Check the selected P-384 ordinary field inversion callback against both exponentiation schedules."""
import argparse
import hashlib
import inspect
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1];PROOF=HERE.parent
sys.path[:0]=[str(HERE),str(PROOF/'client-p384-mont-product'),str(PROOF/'client-p384-mont-decode')]
import check_mont_product as mont
from field_scan import Scan,P,R
import field_vectors
import field_kernel
import pooled_flags
base=mont.base
PINS={'client-p384-affine/evidence.json':'4ba386e34a3eb2fee7a154aad486102cf45400ca75d3a0f5b41792d154a977f7',
      'client-p384-batch-affine/evidence.json':'201067ea5210f0f18f2d5aca2c07d5ad24ebe9eb0bfea10b0cdf80e616a6fa31',
      'client-p384/scalar-evidence.json':'5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998',
      'client-p384-inverse-window/evidence.json':'bfcd6716eb518d782d101b9a1660bff13aa047e2dcae7430912eb046c73a542e',
      'client-p384-mont-product/evidence.json':'d429f2a9ee1c44358ceb8289d22fceab5e8947ab767f852f69a14e79f4916d6e',
      'client-p384-mont-encode/evidence.json':'718e504c2013516498acbfb713b5283ab6bc61ed04cb75936824707c386c294f',
      'client-p384-mont-decode/evidence.json':'5be84afd0f56e5353c58c569e42238784ce991792289870c9907b102062eac57',
      'client-p384-mont-context/evidence.json':'1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5'}
SYMBOLS=tuple(dict.fromkeys((*field_vectors.SYMBOLS,'bn_mod_exp_mont_fixed_top','bn_to_mont_fixed_top','BN_from_montgomery',
       'bn_from_mont_fixed_top','bn_mul_mont_fixed_top','BN_num_bits','BN_is_bit_set','BN_ucmp','BN_CTX_get','BN_CTX_start','BN_CTX_end',
       'BN_is_odd','BN_is_zero','BN_set_word','BN_sub','bn_correct_top','BN_get_flags','BN_nnmod','BN_usub','bn_sub_words','bn_wexpand',
       'bn_expand2','ERR_new','ERR_set_debug','ERR_set_error','BN_add','BN_zero_ex','BN_MONT_CTX_free','BN_set_negative')))
def parents():
    data={}
    for name,h in PINS.items():
        path=PROOF/name;base.checked(path,h);rec=json.loads(path.read_bytes())
        base.require(rec['client_sha256']==mont.CLIENT,'inconsistent parent client')
        for key in ('inputs','inputs_sha256','sources_sha256'):
            for n,h in rec.get(key,{}).items():
                if isinstance(h,str):base.checked(ROOT/n,h)
        data[name.split('/')[0]]=rec
    return data

def controls(code,pcs,solver):
    specs=[('field_minus_three',0x3cc99c,('mov','w1, #3'),'field exponent call source'),
           ('wrong_window_power',0x3a42e4,('mov','w8, wzr'),'final field exponent'),
           ('wrong_identity_complement',0x3a40dc,('orr','v0.16b, v0.16b, v0.16b'),'wrong Montgomery identity'),
           ('wrong_final_accumulator',0x3a43fc,('mov','x1, x23'),'wrong decode'),
           ('misroute_flagged_base',0x3a3dc0,('mov','x1, x23'),'wrong fixed dispatch')]
    results=[]
    for label,pc,op,reason in specs:
        trial={**code,pc:op}
        flags=(4,0,0) if label=='misroute_flagged_base' else (0,0,0)
        try:Scan(trial,pcs,6,flags,False,6,0).run_all(solver)
        except ValueError as exc:
            base.require(reason in str(exc),'wrong semantic control '+str(exc));results.append(label)
        else:raise ValueError('admitted '+label)
    return results

def check(args):
    base.require(__debug__,'Python assertion checking required')
    deps=parents();product=deps['client-p384-mont-product'];ctx=deps['client-p384-mont-context']
    base.checked(args.elf,mont.CLIENT);base.checked(args.solver,product['solver_sha256'])
    base.require(base.capstone.__version__=='5.0.6','unknown decoder');base.checked(Path(base.capstone._cs._name),product['decoder_library_sha256'])
    for n in ('qemu','clang','lld'):
        tool=getattr(args,n);base.checked(Path(shutil.which(str(tool)) or tool),product['native_tool_sha256'][n])
    with patch.object(base,'FUNCS',SYMBOLS):entries,code=base.linked(args.elf)
    pcs={n:int(r['pc'],16) for n,r in entries.items()}
    footprint={n:[r['pc'],r['bytes'],r['sha256']] for n,r in entries.items()}
    for name in ('client-p384-affine','client-p384-batch-affine'):
        rec=deps[name];base.require(rec['routine_sha256']['ossl_ec_GFp_mont_field_inv']==footprint['ossl_ec_GFp_mont_field_inv'][2],'wrong caller method')
    for name,syms in [('client-p384-mont-encode',['bn_to_mont_fixed_top']),('client-p384-mont-decode',['BN_from_montgomery','bn_from_mont_fixed_top']),
                       ('client-p384-mont-product',['bn_mul_mont_fixed_top'])]:
        for s in syms:base.require(deps[name]['linked_symbols'][s]==footprint[s],'wrong numerical leaf')
    window=deps['client-p384-inverse-window']['linked_functions']
    for s in ['bn_mod_exp_mont_fixed_top','bn_to_mont_fixed_top','bn_from_mont_fixed_top','bn_mul_mont_fixed_top']:
        base.require([window[s][k] for k in ('address','bytes','sha256')]==footprint[s],'wrong fixed scanner symbol')
    base.require(ctx['group_fields']['field_context_offset']==120 and int(product['parameters']['field']['modulus'],16)==P,'different field')
    field=ctx['contexts']['field'];batch=deps['client-p384-batch-affine']
    base.require(int(field['modulus_hex'],16)==P and int(field['rr_hex'],16)==R**2%P and field['rr_top']==6 and
                 int(field['n0_hex'],16)*P%(1<<64)==(1<<64)-1 and field['ri']==384 and field['rr_sign']==field['modulus_sign']==0 and
                 batch['exponentiation_call']=='0x3cc9d8' and batch['method_slots']['272']=='ossl_ec_GFp_mont_field_inv','field owner or context constants')
    flagged=json.loads(subprocess.check_output([sys.executable,'-B',HERE/'flagged.py',args.elf],timeout=300))
    base.require(flagged['total_products']==486 and int(flagged['context_n0_required_hex'],16)==(-pow(P,-1,1<<64))%(1<<64),'wrong field fixed path')
    pool=pooled_flags.verify(code,pcs,entries['BN_CTX_get']['bytes'],args.solver)
    good=0;reference=None
    for flags in itertools.product((0,4),repeat=3):
        for alias in (False,True):
            for width in range(7):
                for top in (range(1,7) if width else (0,)):
                    z=Scan(code,pcs,width,flags,alias,top,(int(alias)+width+top)%3)
                    out=z.run_all(args.solver);good+=1
                    if not any(flags):
                        if reference is None:reference=out
                        base.require(out==reference,'numeric shape altered sliding trace')
    fail=[0x3cc994,0x3a3e50,0x3a3fa8,0x3a3eac,0x3a3f80,0x3a3fc4,0x3a4300,0x3a4164,0x3a4408,0x3a3dd4]
    for pc in fail:
        flags=(4,0,0) if pc==0x3a3dd4 else (0,0,0);Scan(code,pcs,6,flags,True,6,1,pc).run_all(args.solver)
    base.require(reference['products']==460 and reference['bit_queries']==387,'sliding schedule')
    negative=controls(code,pcs,args.solver)
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as scratch:theorems=field_kernel.run(args.hol.resolve(),Path(scratch),HERE)
    native=field_vectors.replay(args,entries,P,list(base.historical_signatures()),base.build_linked_runner,mont.CLIENT,HERE)
    inputs=[*sorted(HERE.glob('*.py')),HERE/'field_power.ml',HERE/'public.c',HERE/'README.md',PROOF/'client-p384-mont-decode/decode_machine.py',
            PROOF/'client-p384-inverse-window/check.py',PROOF/'client-p384-inverse-window/schedule.py',PROOF/'client-p384-import/machine.py',
            PROOF/'client-p384-mont-product/check_mont_product.py',PROOF/'client-p384-products/check_products.py',PROOF/'client-p384-products/layout.py',
            PROOF/'client-p384-products/words.py',PROOF/'client-p384-remainder/machine.py']
    return {'schema':1,'client_sha256':mont.CLIENT,'source_revision':product['source_revision'],'parents_sha256':{'proof/'+k:v for k,v in PINS.items()},
          'inputs_sha256':{str(p.relative_to(ROOT)):base.sha(p) for p in inputs},'linked_symbols':footprint,'modulus_hex':f'{P:096x}',
          'exponent_hex':f'{P-2:096x}','callback_callsite':'0x3cc9d8','canonical_input_top':[0,6],'flag_masks_checked':8,
          'pool_return_flags':pool,'flag_fields':['exponent','base','modulus'],
          'actual_callback_flag_masks':[[0,b,m] for b in (0,4) for m in (0,4)],'normalized_input_output_alias_classes':good,'fixed_schedule':flagged,'sliding_schedule':reference,'fixed_stack_mod64':[0,16,32,48],
          'fixed_input_output_aliases':2,'storage_models':['fresh','retained','moving-growth'],'failure_sites':[hex(x) for x in fail],'negative_controls':negative,'field_hol_theorems':theorems,
          'zero_callback_result':0,'positive_callback_result':1,'native':native,'solver_sha256':product['solver_sha256'],
          'native_tool_sha256':product['native_tool_sha256'],'decoder_library_sha256':product['decoder_library_sha256']}
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('elf',type=Path)
    for name in ('hol','clang','lld','qemu'):p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3');p.add_argument('--tmpdir',type=Path)
    print(json.dumps(check(p.parse_args()),sort_keys=True,indent=2))
