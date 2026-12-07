let SETTER_DECODED_GATE = prove
 (`!(f:A ring) a b x y. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
    x IN ring_carrier f /\ y IN ring_carrier f
    ==> (setter_gate f a b x y <=> weierstrass_curve(f,a,b) (SOME(x,y)))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[weierstrass_curve;setter_gate;LET_DEF;LET_END_DEF] THEN FIELD_TAC);;

let SETTER_UNIT_PROJECTION = prove
 (`!(f:A ring) x y. field f /\ x IN ring_carrier f /\ y IN ring_carrier f
    ==> weierstrass_of_jacobian f (x,y,ring_1 f) = SOME(x,y)`,
  SIMP_TAC[weierstrass_of_jacobian;FIELD_NONTRIVIAL;RING_POW_ONE;RING_DIV_1]);;

let SETTER_ENCODED_EQUALITY = prove
 (`!(f:A ring) a b r. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
    r IN ring_carrier f /\ ~(r=ring_0 f)
    ==> (ring_mul f a r = ring_mul f b r <=> a=b)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let SETTER_MONT_ADD = prove
 (`!(f:A ring) a b r. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
    r IN ring_carrier f ==> ring_add f (ring_mul f a r) (ring_mul f b r) =
                             ring_mul f (ring_add f a b) r`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let SETTER_SELECTED_P384 = prove
 (`!x y. let f = integer_mod_ring p_384 in
    x IN ring_carrier f /\ y IN ring_carrier f
    ==> (setter_gate f (ring_neg f (ring_of_num f 3)) (ring_of_num f b_384) x y <=>
         weierstrass_curve(f,ring_neg f (ring_of_num f 3),ring_of_num f b_384) (SOME(x,y))) /\
         weierstrass_of_jacobian f (x,y,ring_1 f) = SOME(x,y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN CONJ_TAC THENL
  [MATCH_MP_TAC SETTER_DECODED_GATE; MATCH_MP_TAC SETTER_UNIT_PROJECTION] THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING;PRIME_P384;RING_OF_NUM;RING_NEG]);;

List.iter (fun th -> if hyp th<>[] || frees(concl th)<>[] then failwith "open setter theorem")
 [SETTER_DECODED_GATE;SETTER_UNIT_PROJECTION;SETTER_ENCODED_EQUALITY;SETTER_MONT_ADD;SETTER_SELECTED_P384];;
Hol_lib.check_axioms ();; print_endline "P384_SETTER_CURVE_CLOSED";;
