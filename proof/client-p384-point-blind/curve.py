"""Compile the actual decoded field trace against the stock Jacobian definitions."""
import hashlib
import importlib.util
from pathlib import Path

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('p384_curve_replay',HERE.parent/'client-p384-point-double/algebra.py')
stock=importlib.util.module_from_spec(spec);spec.loader.exec_module(stock)


def kernel(args,steps,result):
    assignments=[]
    for i,(op,a,b) in enumerate(steps):
        if op!='mul':raise ValueError('unknown decoded operation')
        assignments.append(f'let v{i} = ring_mul f {a} {b} in')
    expr=' '.join(assignments)+' ('+','.join(result)+')'
    export=f'''let actual_blinder = new_definition
 `actual_blinder (f:A ring) (x,y,z) l = {expr}`;;
let BLIND_LINKED_TRACE = prove
 (`!(f:A ring) x y z l. field f /\\ jacobian_point f (x,y,z) /\\ l IN ring_carrier f
     ==> actual_blinder f (x,y,z) l = blinded_triple f (x,y,z) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jacobian_point] THEN STRIP_TAC THEN
  REWRITE_TAC[actual_blinder;blinded_triple;LET_DEF;LET_END_DEF;PAIR_EQ] THEN FIELD_TAC);;
let BLIND_LINKED_POINT = prove
 (`!(f:A ring) x y z l. field f /\\ jacobian_point f (x,y,z) /\\ l IN ring_carrier f /\\ ~(l=ring_0 f)
   ==> weierstrass_of_jacobian f (actual_blinder f (x,y,z) l) = weierstrass_of_jacobian f (x,y,z)`,
  SIMP_TAC[BLIND_LINKED_TRACE;BLIND_SAME_WEIERSTRASS]);;
let BLIND_LINKED_P384 = prove
 (`!x y z l. let f = integer_mod_ring p_384 in
  jacobian_point f (x,y,z) /\\ l IN ring_carrier f /\\ ~(l=ring_0 f)
  ==> weierstrass_of_jacobian f (actual_blinder f (x,y,z) l) = weierstrass_of_jacobian f (x,y,z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC BLIND_LINKED_POINT THEN ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING;PRIME_P384]);;
List.iter (fun th -> if hyp th <> [] || frees(concl th) <> [] then failwith "unclosed blinding theorem")
 [BLIND_SAME_WEIERSTRASS;BLIND_STAYS_ON_CURVE;BLIND_LINKED_TRACE;BLIND_LINKED_POINT;BLIND_LINKED_P384;BLIND_DECODE_MONT_PRODUCT;BLIND_DECODE_MONT_ENCODE];;
Hol_lib.check_axioms ();; print_endline "P384_BLIND_PROJECTIVE_CLOSED";;
'''
    body=(HERE/'group.ml').read_text()+'\n'+export
    count=stock.execute_article(args,body,'P384_BLIND_PROJECTIVE_CLOSED')
    return {'source_files':count,'article_sha256':hashlib.sha256(body.encode()).hexdigest(),
            'closed':['BLIND_SAME_WEIERSTRASS','BLIND_STAYS_ON_CURVE','BLIND_LINKED_TRACE','BLIND_LINKED_POINT','BLIND_LINKED_P384',
                      'BLIND_DECODE_MONT_PRODUCT','BLIND_DECODE_MONT_ENCODE']}
