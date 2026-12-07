let blinded_triple = new_definition
 `blinded_triple (f:A ring) (x,y,z) l =
    (ring_mul f x (ring_pow f l 2),
     ring_mul f y (ring_pow f l 3),
     ring_mul f z l)`;;
let BLIND_SAME_WEIERSTRASS = prove
 (`!(f:A ring) x y z l.
    field f /\ jacobian_point f (x,y,z) /\ l IN ring_carrier f /\ ~(l=ring_0 f)
    ==> weierstrass_of_jacobian f (blinded_triple f (x,y,z) l) =
        weierstrass_of_jacobian f (x,y,z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jacobian_point] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[blinded_triple;weierstrass_of_jacobian;FIELD_MUL_EQ_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ;PAIR_EQ] THEN FIELD_TAC);;
let BLIND_STAYS_ON_CURVE = prove
 (`!(f:A ring) a b x y z l.
    field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
    jacobian_curve(f,a,b) (x,y,z) /\ l IN ring_carrier f
    ==> jacobian_curve(f,a,b) (blinded_triple f (x,y,z) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[blinded_triple;jacobian_curve] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL;RING_POW] THEN FIELD_TAC);;

let BLIND_DECODE_MONT_PRODUCT = prove
 (`!(f:A ring) a b r.
   field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\ r IN ring_carrier f /\ ~(r=ring_0 f)
   ==> ring_div f (ring_div f (ring_mul f a b) r) r =
       ring_mul f (ring_div f a r) (ring_div f b r)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;
let BLIND_DECODE_MONT_ENCODE = prove
 (`!(f:A ring) l r.
   field f /\ l IN ring_carrier f /\ r IN ring_carrier f /\ ~(r=ring_0 f)
   ==> ring_div f (ring_mul f l r) r = l`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;
