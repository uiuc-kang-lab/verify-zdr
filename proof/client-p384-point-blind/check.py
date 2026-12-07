#!/usr/bin/env python3
"""Check linked secp384r1 coordinate blinding and the represented group point."""
import argparse
import json
from pathlib import Path
import shutil
import sys
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'client-p384-mont-encode'))
from check_encode import base,PCs,CLIENT
from curve import kernel
from compare import verify as compare
from native import replay,SYMS
from trace import (NAMES,GROUP_METHOD,SLOTS,WNAF,DISPATCH,BLIND,FIELD,START,RETURN,
                   P,blind,sampler)
from dispatch import relro

PARENTS={
    'point-mul':'70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e',
    'scalar-flags':'8c49853348dfb5b71332ddc14085a25f15558457ec659f015de8782bafa7d830',
    'point-double':'2225ad9eaf1e1999411531f838cc33c9ee63c7ed702d7d61c874e2128259f7af',
    'mont-context':'1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5',
    'mont-product':'d429f2a9ee1c44358ceb8289d22fceab5e8947ab767f852f69a14e79f4916d6e',
    'mont-encode':'718e504c2013516498acbfb713b5283ab6bc61ed04cb75936824707c386c294f',
    'mont-decode':'5be84afd0f56e5353c58c569e42238784ce991792289870c9907b102062eac57',
    'mont-short':'ca542d62e29796e865a7e12801dc7bea69a54bc5147835d219c2b7b6a3577a09',
}
C_SOURCE={
    'ec/ecp_smpl.c':'3838b36e04cc6e3c9215ccda751e504ef51171d809d4987841869865d9b65150',
    'ec/ecp_mont.c':'0c3a39e076989d460913ad5e5a5e41c038bc114c17eb8098f3484401f302f451',
    'ec/ec_mult.c':'cd89eb676e787265eb94dd084ae5a7c2119b7861cc8cfa7d1db44f1603335484',
    'ec/ec_lib.c':'a30a0ec04a9789d1a5a6059362923c21407c963c81dbfa6fa1db57e3926603ff',
    'bn/bn_rand.c':'cb28bd36f1c9ec65f97b62378b70bcca4008dacc4b79975d0897e31f36f0348c',
}


def verify(args):
    base.require(__debug__,'normal Python assertion checking required')
    parent={};pins={}
    for name,digest in PARENTS.items():
        f=HERE.parent/f'client-p384-{name}'/'evidence.json'
        base.checked(f,digest);r=json.loads(f.read_bytes())
        base.require(r['client_sha256']==CLIENT,'different parent client');parent[name]=r
        pins[str(f.relative_to(ROOT))]=digest
    if args.openssl is None:
        [args.openssl]=list((ROOT/'.tools/cargo/registry/src').glob('*/openssl-src-300.6.1+3.6.3/openssl/crypto'))
    for rel,digest in C_SOURCE.items():base.checked(args.openssl/rel,digest)
    base.checked(args.elf,CLIENT);prev=parent['mont-short'];base.checked(args.solver,prev['solver_sha256'])
    base.checked(Path(base.capstone._cs._name),prev['decoder_library_sha256'])
    base.require(base.capstone.__version__=='5.0.6','wrong decoder')
    for tool in ('clang','qemu','lld'):
        base.checked(Path(shutil.which(str(getattr(args,tool))) or getattr(args,tool)),prev['native_tool_sha256'][tool])
    names=tuple(dict.fromkeys([*NAMES,*SYMS,'__libc_start_main']))
    with patch.object(base,'FUNCS',names):entries,code=base.linked(args.elf)
    pcs=PCs(entries);raw=args.elf.read_bytes()
    slots={k:int.from_bytes(relro(raw,GROUP_METHOD+k,8),'little') for k in SLOTS}
    base.require(all(pcs[name]==slots[k] for k,name in SLOTS.items()),'unexpected selected method')
    base.require(parent['scalar-flags']['linked_symbols']['BN_num_bits']['sha256']==entries['BN_num_bits']['sha256'],
                 'different bit length function')
    comparisons=compare(args.solver,code,pcs)
    caller=parent['point-mul']
    base.require(all(caller['routine_sha256'][s]==entries[s]['sha256'] for s in (WNAF,DISPATCH,BLIND))
                 and caller['method_slots']['408']==BLIND,'wrong selected caller')
    for n,owner in [(FIELD+'mul','mont-short'),(FIELD+'sqr','mont-short'),
                    ('BN_mod_mul_montgomery','mont-short'),('BN_to_montgomery','mont-encode')]:
        e=entries[n];base.require(parent[owner]['linked_symbols'][n]==[e['pc'],e['bytes'],e['sha256']],
                                 'field contract leaf differs')
    ff=parent['mont-context']['contexts']['field'];radix=1<<384
    base.require(int(ff['modulus_hex'],16)==P and ff['modulus_top']==ff['rr_top']==6 and ff['ri']==384
                 and int(ff['rr_hex'],16)==radix**2%P and ff['modulus_sign']==ff['rr_sign']==0
                 and parent['mont-context']['group_fields']['field_context_offset']==120,'wrong field context')
    base.require(int(parent['mont-product']['parameters']['field']['radix_inverse'],16)*radix%P==1,
                 'wrong field radix inverse')
    enc=parent['mont-encode']['successful_classes']['field_selected']
    base.require({r['input_top'] for r in enc if r['entry']=='BN_to_montgomery' and r['layout']=='in-place'
                  and r['rr_physical_top']==6}==set(range(7)),'incomplete in-place encoding')
    base.require(code[START-4]==('cbz','w0, #0x3c9a80')
                 and code[START-12]==('bl',f'#{pcs["EC_POINT_copy"]:#x}')
                 and code[RETURN-4]==('bl',f'#{pcs[DISPATCH]:#x}'),'wrong first-copy call')
    paths={}
    for scenario in ['done','repeat','rng','scratch',*[f'field-{i}' for i in range(6)]]:
        for flag in (0,1):
            for width in (range(1,7) if scenario in ('done','repeat') else (1,)):
                r=blind(code,pcs,slots,scenario,flag,width)
                if scenario=='done':completed=r
                paths[scenario]={'return':r['status'],'field_entries_reached':len(r['field_calls']),
                                 'point_flag':'cleared' if scenario in ('done','repeat') else 'preserved'}
    for j in range(99):sampler(code,pcs,j,'accept')
    for j in range(100):sampler(code,pcs,j,'rng-fail')
    sampler(code,pcs,99,'exhaust')
    # Once this comparison sign has been consumed, neither the positive nor
    # zero comparator magnitude is live into the next draw.
    base.require([code[pc] for pc in (0x3aca0c,0x3aca10,0x3aca14)]==[
        ('mov','w8, w0'),('mov','w0, #1'),('tbz','w8, #0x1f, #0x3ac9d4')], 'unexpected comparison sign consumer')
    sampler(code,pcs,98,'accept',upper_sign_result=0)
    sampler(code,pcs,99,'exhaust',upper_sign_result=0)
    def changed(pc,opcode,operands):return {**code,pc:(opcode,operands)}
    controls={}
    for name,fn in [
        ('square Z in place of scaling it',lambda:blind(changed(0x3d4e50,'mov','x3, x1'),pcs,slots)),
        ('retain Z-is-one on completed arithmetic',lambda:blind(changed(0x3d4ef0,'mov','w21, w21'),pcs,slots)),
        ('encode under the order context',lambda:blind(changed(0x3cca54,'ldr','x8, [x0, #0x90]'),pcs,slots)),
        ('accept the upper comparison class',lambda:sampler(changed(0x3aca14,'tbnz','w8, #0x1f, #0x3ac9d4'),pcs,2,'accept')),
    ]:
        try:fn()
        except ValueError as error:controls[name]=str(error)
        else:raise ValueError('semantic control accepted: '+name)
    closed=kernel(args,completed['operations'],completed['coordinates'])
    native=replay(args,ROOT,entries,base.build_linked_runner,CLIENT)
    files=[*sorted(HERE.glob('*.py')),HERE/'group.ml',HERE/'public.c',ROOT/'Cargo.lock',
           HERE.parent/'client-p384-point-double/algebra.py',HERE.parent/'client-p384/dispatch.py',
           HERE.parent/'client-p384/fixture.S',HERE.parent/'client-p384-products/check_products.py',
           HERE.parent/'client-p384-products/layout.py',HERE.parent/'client-p384-products/words.py',
           HERE.parent/'client-p384-mont-encode/check_encode.py',HERE.parent/'client-p384-mont-encode/encode.py',
           HERE.parent/'client-p384-remainder/machine.py',ROOT/'experiments/static-sha256/check_primitive_vectors.py']
    return dict(schema=1,client_sha256=CLIENT,source_revision=prev['source_revision'],parents_sha256=pins,
        inputs_sha256={str(f.relative_to(ROOT)):base.sha(f) for f in files},openssl_crypto_sources_sha256=C_SOURCE,
        native_tool_sha256=prev['native_tool_sha256'],decoder_library_sha256=prev['decoder_library_sha256'],
        linked_symbols={n:[entries[n][k] for k in ('pc','bytes','sha256')] for n in NAMES},
        wnaf_blinding_call='0x3c9998',group_method=hex(GROUP_METHOD),
        relro_slots={k:[n,hex(slots[k])] for k,n in SLOTS.items()},selected_prime_hex=hex(P),
        native_cmp_width_difference_classes=comparisons,solver_sha256=prev['solver_sha256'],
        private_range={'primitive':'bnrand','bits':384,'private_mode':2,'strength':0,'compared_positions':99,
                       'successful_positions':99,'rng_failure_positions':100,'exhaustion_draw':100,
                       'zero_output':'checked retry frame, any finite number of outer repetitions'},
        completed_field_calls=completed['field_calls'],decoded_operations=completed['operations'],coordinates=completed['coordinates'],
        classified_returns=paths,field_helper_failure_postcondition='saved successful draw status; affected coordinate value unspecified',
        initial_z_flags=[0,1],nonzero_lambda_tops=list(range(1,7)),hol=closed,native=native,rejected_semantic_controls=controls)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('elf',type=Path)
    p.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3')
    for name in ('hol','qemu','clang','lld'):p.add_argument('--'+name,type=Path,required=True)
    for name in ('hol-fifo','hol-shared','openssl','tmpdir'):p.add_argument('--'+name,type=Path)
    p.add_argument('--hol-include',action='append',default=[],type=Path)
    args=p.parse_args()
    for name in ('elf','qemu','clang','lld'):
        setattr(args,name,getattr(args,name).resolve())
    print(json.dumps(verify(args),sort_keys=True,indent=2))
