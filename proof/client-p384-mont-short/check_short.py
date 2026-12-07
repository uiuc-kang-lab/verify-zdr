"""Verify native Montgomery field multiplication and squaring on short operand descriptors."""
import argparse
import json
from pathlib import Path
import shutil
import struct
import sys
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
ENC=HERE.parent/'client-p384-mont-encode';DEC=HERE.parent/'client-p384-mont-decode'
sys.path.insert(0,str(ENC))
import check_encode as parent
from square import square
from encode import EncodeMachine,R
from layout import require
from words import solve
base=parent.base
P,N=parent.P,parent.N
SYMS=tuple(dict.fromkeys([*parent.SYMS,'bn_sqr_comba4','ossl_ec_GFp_mont_field_mul','ossl_ec_GFp_mont_field_sqr']))

from short_route import route,ordinary,MUL,PUBLIC,FIELD,SQUARE
from short_vectors import replay

PINS={ENC/'evidence.json':'718e504c2013516498acbfb713b5283ab6bc61ed04cb75936824707c386c294f',
      DEC/'evidence.json':'5be84afd0f56e5353c58c569e42238784ce991792289870c9907b102062eac57'}
SHAPES=[(a,b) for a in range(7) for b in range(7) if (a,b)!=(6,6)]


def algebra(solver,m):
    decl=lambda ns:[f'(declare-const {x} Int)' for x in ns.split()]
    # Canonical inputs and M<R give exactly the word-reducer range.
    solve(solver,'QF_NIA',decl('a b'),[f'(and (<= 0 a) (< a {m}) (<= 0 b) (< b {m}))'],
          f'(and (<= 0 (* a b)) (< (* a b) {m*R}))')
    # Canonical inputs encoded from x,y satisfy A=R*x-M*k, B=R*y-M*l.
    # An exact polynomial certificate relates their REDC output to x*y in Montgomery form.
    inv=pow(R,-1,m);j=(inv*R-1)//m
    require(inv*R==1+m*j,'non-invertible radix')
    aa=f'(- (* {R} x) (* {m} k))';bb=f'(- (* {R} y) (* {m} l))'
    delta=f'(+ (* {j*R} x y) (* {-inv*R} x l) (* {-inv*R} y k) (* {inv*m} k l))'
    solve(solver,'QF_NIA',decl('x y k l'),[],f'(= (* {inv} {aa} {bb}) (+ (* {R} x y) (* {m} {delta})))')
    # h+M*q = inv*A*B, as proven by the linked reducer. Combine congruence
    # with its canonical range to identify h uniquely.
    solve(solver,'QF_LIA',decl('h q target d'),[f'(= (+ h (* {m} q)) (+ target (* {m} d)))',
          f'(and (<= 0 h) (< h {m}))'],f'(= h (mod target {m}))')


def mutations(solver,code,pcs):
    dec=base.capstone.Cs(base.capstone.CS_ARCH_ARM64,base.capstone.CS_MODE_ARM)
    def changed(pc,word):
        ins,=dec.disasm(struct.pack('<I',word),pc)
        return {**code,pc:(ins.mnemonic,ins.op_str)}
    # Concrete, feasible samples refute each altered arithmetic body.
    square(solver,changed(0x3a21b4,0xab0803e8),pcs,4,True)
    square(solver,changed(0x3ade74,0xaa1503e2),pcs,3,True)
    errors={'drop_a_Comba_cross_term':'sat, exact concrete factors','add_cross_terms_in_place_of_diagonal_squares':'sat, exact concrete factors'}
    cases=[('pass_left_source_as_reducer_scratch',0x3a8390,0xaa1603e1,3,5,'right',FIELD),
           ('store_wrong_product_top',0x3ab7a8,0xb9000afa,1,4,'left',FIELD),
           ('pass_other_object_as_square_destination',0x3cc8f0,0xaa0203e0,4,4,'square',SQUARE)]
    for label,pc,word,a,b,mode,entry in cases:
        try:route(changed(pc,word),pcs,P,a,b,mode,entry)
        except ValueError as exc:errors[label]=str(exc)
        else:raise ValueError('route mutation survived')
    return errors


def verify(args):
    require(__debug__,'normal Python assertion checks required')
    for p,expected in PINS.items():base.checked(p,expected)
    enc=json.loads((ENC/'evidence.json').read_text());red=json.loads((DEC/'evidence.json').read_text())
    for receipt in (enc,red):
        for k,v in receipt['inputs_sha256'].items():base.checked(ROOT/k,v)
    base.checked(args.elf,parent.CLIENT);base.checked(args.solver,enc['solver_sha256'])
    base.checked(Path(base.capstone._cs._name),enc['decoder_library_sha256'])
    require(base.capstone.__version__=='5.0.6','different decoder')
    for name in ('clang','lld','qemu'):
        base.checked(Path(shutil.which(str(getattr(args,name))) or getattr(args,name)),enc['native_tool_sha256'][name])
    with patch.object(base,'FUNCS',SYMS):entries,code=base.linked(args.elf)
    pcs=parent.PCs(entries)
    for k in ('bn_mul_words','bn_mul_add_words','bn_correct_top','bn_from_montgomery_word'):
        require(entries[k]['sha256']==enc['linked_symbols'][k][2],'different predecessor symbol')
    require(entries['bn_from_montgomery_word']['sha256']==red['linked_symbols']['bn_from_montgomery_word'][2],
            'decoder body mismatch')
    square_addresses={str(w):square(args.solver,code,pcs,w) for w in range(1,6)}
    product_addresses={f'{a}x{b}':ordinary(args.solver,code,pcs,a,b) for a,b in SHAPES if a and b}
    sites=set();classes=[];counts={};old_tops=set()
    for domain,m in [('order',N),('field',P)]:
        algebra(args.solver,m)
        for entry in [MUL,PUBLIC,*([FIELD,SQUARE] if domain=='field' else [])]:
            key=domain+'/'+entry;counts[key]=0
            for a,b in SHAPES:
                modes=[] if entry==SQUARE else ['disjoint','left','right']
                if a==b:modes+=['square','square-in-place']
                for mode in modes:
                    for move_product,move_result in ((False,False),(False,True),(True,False),(True,True)):
                        used,_=route(code,pcs,m,a,b,mode,entry,move_scratch=move_product,move_result=move_result)
                        sites.update(used)
                    old_tops.add(a+b if a and b else 0)
                    counts[key]+=1;classes.append((domain,m,a,b,mode,entry))
    fails=[]
    for a,b,mode,event in [(2,5,'left','temp'),(5,1,'right','grow'),(3,6,'disjoint','reduce'),
                             (4,4,'square-in-place','square_temp'),(5,5,'square','reduce')]:
        _,calls=route(code,pcs,P,a,b,mode,MUL,fail=event);fails.append(calls)
    negative=mutations(args.solver,code,pcs)
    native=replay(args,ROOT,entries,classes,base.build_linked_runner,parent.CLIENT)
    files=[*sorted(HERE.glob('*.py')),HERE/'public.c',ENC/'encode.py',ENC/'check_encode.py',
           ROOT/'proof/client-p384-products/layout.py',ROOT/'proof/client-p384-products/words.py',
           ROOT/'proof/client-p384-remainder/machine.py',ROOT/'proof/client-p384/fixture.S']
    return {'schema':1,'client_sha256':parent.CLIENT,'source_revision':enc['source_revision'],
            'parents_sha256':{str(p.relative_to(ROOT)):h for p,h in PINS.items()},
            'inputs_sha256':{str(p.relative_to(ROOT)):base.sha(p) for p in files},'solver_sha256':enc['solver_sha256'],
            'decoder_library_sha256':enc['decoder_library_sha256'],'native_tool_sha256':enc['native_tool_sha256'],
            'distinct_factor_physical_top_pairs':SHAPES,'same_source_square_tops':list(range(6)),
            'proven_distinct_object_layouts':['separate output','overwrite left','overwrite right'],
            'proven_same_object_layouts':['separate output','overwrite source'],
            'ordinary_product_body_instructions_by_positive_shape':product_addresses,
            'square_body_instructions_by_positive_top':square_addresses,'routed_classes':counts,
            'routed_successes':len(classes),'retained_or_relocated_allocation_replays':4*len(classes),'wrapper_distinct_instruction_addresses':len(sites),
            'word_reducer_old_tops':sorted(old_tops),'rejected_semantic_controls':negative,'failure_schedules':fails,
            'canonical_formula':'A*B*R^-1 mod M; if A=xR mod M and B=yR mod M, result=x*y*R mod M',
            'native':native,'linked_symbols':{k:[e['pc'],e['bytes'],e['sha256']] for k,e in entries.items()
                   if k in {MUL,PUBLIC,FIELD,SQUARE,'bn_sqr_normal','bn_sqr_comba4','bn_sqr_words','bn_add_words',
                            'bn_sqr_fixed_top','bn_mul_fixed_top','bn_mul_normal','bn_mul_words','bn_mul_add_words','bn_from_montgomery_word'}}}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('elf',type=Path);cli.add_argument('--solver',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/z3')
    for name in ('clang','lld','qemu'):cli.add_argument('--'+name,type=Path,required=True)
    cli.add_argument('--tmpdir',type=Path)
    print(json.dumps(verify(cli.parse_args()),indent=2,sort_keys=True))
