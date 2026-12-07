"""Check the native forward conversion into both selected secp384r1 Montgomery domains."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import sys
import tempfile
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1];ORD=HERE.parent/'client-p384-products';MONT=HERE.parent/'client-p384-mont-product'
sys.path.insert(0,str(ORD))
import check_products as base
from encode import encode,R
from words import BASE,solve
from dispatch import P,N,CLIENT

SYMS=tuple(dict.fromkeys([*base.FUNCS,'EC_GROUP_dup','BN_new','BN_to_montgomery','bn_to_mont_fixed_top','BN_mod_mul_montgomery',
      'bn_mul_mont_fixed_top','bn_from_montgomery_word','bn_sqr_fixed_top','bn_sqr_normal','bn_sqr_words','bn_add_words',
      'bn_mul_mont','BN_MONT_CTX_new','BN_MONT_CTX_set','BN_MONT_CTX_free']))
class PCs(dict):
    def __init__(self,entries):
        super().__init__((k,int(v['pc'],16)) for k,v in entries.items())
        self.by_pc={pc:k for k,pc in self.items()}

from encode_vectors import replay

PINS={ORD/'evidence.json':'00082bc1a42eea3adf00b4a12cac4eb3fb93ebed12aea43c8f47a5705daeb8d9',
      MONT/'evidence.json':'d429f2a9ee1c44358ceb8289d22fceab5e8947ab767f852f69a14e79f4916d6e'}
FIXED='bn_to_mont_fixed_top'
PUBLIC='BN_to_montgomery'


def algebra(solver,m):
    rr=R*R%m;inv=pow(R,-1,m);k=(rr*inv-R)//m
    base.require(0<rr<m<R and (R*inv)%m==1 and rr*inv==R+k*m,'bad Montgomery constants')
    # h is the concrete emitted 6-word output at either arithmetic cut. The
    # body fixes t=a*RR. The reducer's canonical residue contract gives q.
    args=[f'(declare-const {v} Int)' for v in ('a','t','h','q')]
    facts=[f'(and (<= 0 a) (< a {m}))',f'(= t (* {rr} a))',
           f'(= (* {inv} t) (+ h (* {m} q)))',f'(and (<= 0 h) (< h {m}))']
    solve(solver,'QF_LIA',args,[facts[0],facts[1]],f'(and (<= 0 t) (< t {m*R}))')
    solve(solver,'QF_LIA',args,facts,f'(= (* {R} a) (+ h (* {m} (- q (* {k} a)))))')
    solve(solver,'QF_LIA',args,[f'(= a (+ h (* {m} q)))',f'(and (<= 0 h) (< h {m}))'],
          f'(= (mod a {m}) h)')
    # The same successful reducer may not be used as an identity conversion.
    solve(solver,'QF_LIA',args,[*facts,'(= a 1)'],'(= h a)','sat')
    return {'rr_hex':hex(rr),'rr_significant_limbs':(rr.bit_length()+63)//64,'radix_inverse_hex':hex(inv),
            'reducer_input_upper_bound_exclusive':str(m*R)}


def failures(solver,code,pcs):
    cases=[(N,1,'separate','get'),(N,2,'in-place','expand'),(N,3,'separate','reduce'),
           (P,5,'RR-input','square_get'),(P,5,'RR-input','expand'),(P,5,'RR-input','reduce'),
           (N,6,'in-place','expand')]
    return [encode(solver,code,pcs,m,w,FIXED,mode,issue)['events'] for m,w,mode,issue in cases]


def controls(solver,code,pcs):
    cases=[('set_short_product_top_to_left_width',0x3ab7a8,0xb9000afa,P,3,'separate'),
           ('reduce_the_left_operand',0x3a8390,0xaa1603e1,N,2,'separate'),
           ('give_mul_the_mont_context_as_scratch_context',0x3a8380,0xaa1403e3,N,4,'in-place'),
           ('drop_a_diagonal_square',0x3a0e94,0xaa0803e8,P,5,'RR-input'),
           ('use_RR_as_output_instead_of_requested_destination',0x3a838c,0xaa1703e0,P,5,'RR-input')]
    answer={}
    decoder=base.capstone.Cs(base.capstone.CS_ARCH_ARM64,base.capstone.CS_MODE_ARM)
    for label,pc,word,m,w,mode in cases:
        ins,=decoder.disasm(struct.pack('<I',word),pc)
        mutant={**code,pc:(ins.mnemonic,ins.op_str)}
        try:encode(solver,mutant,pcs,m,w,FIXED,mode)
        except ValueError as error:answer[label]=str(error)
        else:raise ValueError('mutation survived '+label)
    return answer


def verify(args):
    base.require(__debug__,'normal Python assertion checking required')
    for file,expected in PINS.items():base.checked(file,expected)
    ordinary=json.loads((ORD/'evidence.json').read_text())
    core=json.loads((MONT/'evidence.json').read_text())
    for source,expected in ordinary['inputs_sha256'].items():base.checked(ROOT/source,expected)
    for source,expected in core['inputs_sha256'].items():base.checked(ROOT/source,expected)
    base.checked(args.elf,CLIENT);base.checked(args.solver,ordinary['solver_sha256'])
    base.checked(Path(base.capstone._cs._name),ordinary['decoder_library_sha256'])
    base.require(base.capstone.__version__==ordinary['decoder_version'],'different decoder')
    for name in ('clang','lld','qemu'):
        base.checked(Path(shutil.which(str(getattr(args,name))) or getattr(args,name)),ordinary['native_tool_sha256'][name])
    with patch.object(base,'FUNCS',SYMS):entries,code=base.linked(args.elf)
    pcs=PCs(entries)
    for name in ('bn_mul_words','bn_mul_add_words','bn_mul_fixed_top','bn_mul_normal','bn_correct_top'):
        base.require(entries[name]['sha256']==ordinary['linked_symbols'][name][2],'different product or normalization implementation')
    base.require(entries['bn_mul_mont']['sha256']==core['linked_symbols']['bn_mul_mont'][2],'different raw core')
    routes={};counts={};touched=set();params={}
    for label,m in [('order',N),('field',P)]:
        params[label]=algebra(args.solver,m)
        base.require(R**2%m==int(core['parameters'][label]['rr'],16),'different RR from multiplier')
    for label,m,width_rr in [('order_selected',N,6),('field_selected',P,6),('field_normalized_RR',P,5)]:
        classes=[]
        for entry in (FIXED,PUBLIC):
            for width in range(7):
                modes=['separate','in-place',*(['RR-input'] if width==width_rr else [])]
                for mode in modes:
                    r=encode(args.solver,code,pcs,m,width,entry,mode,rr_top=width_rr)
                    touched.update(r['touched'])
                    key=r['route'];counts[key]=counts.get(key,0)+1
                    classes.append(dict(entry=entry,input_top=width,rr_physical_top=width_rr,layout=mode,route=key,
                                        row_count=r['word_rows'],product_top=r['reducer_input_top']))
        routes[label]=classes
    failure=failures(args.solver,code,pcs);negative=controls(args.solver,code,pcs)
    native=replay(args,ROOT,entries,N,P,base.build_linked_runner,CLIENT)
    files=[HERE/'check_encode.py',HERE/'encode.py',HERE/'encode_vectors.py',HERE/'public.c',
           ORD/'check_products.py',ORD/'layout.py',ORD/'words.py',HERE.parent/'client-p384-remainder/machine.py',
           HERE.parent/'client-p384/fixture.S',ROOT/'experiments/static-sha256/check_primitive_vectors.py']
    return {'schema':1,'client_sha256':CLIENT,'source_revision':ordinary['source_revision'],
            'parents_sha256':{str(k.relative_to(ROOT)):v for k,v in PINS.items()},
            'inputs_sha256':{str(f.relative_to(ROOT)):base.sha(f) for f in files},
            'native_tool_sha256':ordinary['native_tool_sha256'],'solver_sha256':ordinary['solver_sha256'],
            'decoder_library_sha256':ordinary['decoder_library_sha256'],'parameters':params,'shape_counts':counts,
            'successful_classes':routes,'successful_distinct_instruction_addresses':len(touched),'failed_call_schedules':failure,
            'numeric_result_under_word_reducer_contract':'a*2^384 mod m',
            'required_word_reducer':{'entry':hex(pcs['bn_from_montgomery_word']),
                  'x0':'requested destination, distinct from scratch','x1':'writable scratch holds full exact a*RR at top 0..12, sign zero',
                  'x2':'original Montgomery context, six-word modulus, sign zero, matching n0',
                  'success':'output top 6 sign zero and value T*R^-1 mod m for 0<=T<m*R'},
            'rejected_semantic_controls':negative,'rejected_identity_formula_moduli':['order','field'],'native':native,
            'linked_symbols':{name:[e['pc'],e['bytes'],e['sha256']] for name,e in entries.items()
                              if name in set(SYMS)-set(base.FUNCS) or name in ('bn_mul_fixed_top','bn_mul_normal','bn_mul_words','bn_mul_add_words','bn_correct_top')}}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('elf',type=Path);cli.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3')
    for name in ('clang','lld','qemu'):cli.add_argument('--'+name,type=Path,required=True)
    cli.add_argument('--tmpdir',type=Path)
    print(json.dumps(verify(cli.parse_args()),indent=2,sort_keys=True))
