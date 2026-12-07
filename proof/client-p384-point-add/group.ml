(* Coordinates denote the decoded Montgomery field elements. Subtracting
   left minus right changes the signs of output Y and Z relative to the
   stock unexceptional formula; both triples denote the same affine point. *)
let linked_add_finite = new_definition
 `linked_add_finite (f:A ring) (x1,y1,z1) (x2,y2,z2) =
   let u = ring_mul f x1 (ring_pow f z2 2)
   and v = ring_mul f x2 (ring_pow f z1 2)
   and s = ring_mul f y1 (ring_pow f z2 3)
   and t = ring_mul f y2 (ring_pow f z1 3) in
   let h = ring_sub f u v and d = ring_sub f s t in
   let n = ring_mul f (ring_add f u v) (ring_pow f h 2) in
   let xx = ring_sub f (ring_pow f d 2) n in
   let yy = ring_div f (ring_sub f
                (ring_mul f d (ring_sub f n (ring_mul f (ring_of_num f 2) xx)))
                (ring_mul f (ring_add f s t) (ring_pow f h 3))) (ring_of_num f 2) in
   xx, yy, ring_mul f (ring_mul f z1 z2) h`;;
let linked_sign_pair = new_definition
 `linked_sign_pair (f:A ring) (x,y,z) = (x,ring_neg f y,ring_neg f z)`;;

let LINKED_ADD_REFLECT = prove
 (`!(f:A ring) a b x y z u v w.
    field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
    jacobian_point f (x,y,z) /\ jacobian_point f (u,v,w) /\
    ~(z = ring_0 f) /\ ~(w = ring_0 f)
    ==> linked_add_finite f (x,y,z) (u,v,w) =
        linked_sign_pair f (jacobian_add_unexceptional (f,a,b) (x,y,z) (u,v,w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jacobian_point;FIELD_CHAR_NOT23] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[linked_add_finite;jacobian_add_unexceptional;linked_sign_pair;LET_DEF;LET_END_DEF;PAIR_EQ] THEN
  FIELD_TAC THEN NOT_RING_CHAR_DIVIDES_TAC);;

let LINKED_ADD_SIGN_DECODE = prove
 (`!(f:A ring) x y z. field f /\ jacobian_point f (x,y,z)
    ==> weierstrass_of_jacobian f (linked_sign_pair f (x,y,z)) =
        weierstrass_of_jacobian f (x,y,z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jacobian_point] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[linked_sign_pair;weierstrass_of_jacobian;RING_NEG_EQ_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ;PAIR_EQ] THEN FIELD_TAC);;

let LINKED_ADD_CHORD_GROUP = prove
 (`!(f:A ring) a b x y z u v w.
    field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
    a IN ring_carrier f /\ b IN ring_carrier f /\
    jacobian_point f (x,y,z) /\ jacobian_point f (u,v,w) /\
    ~(z = ring_0 f) /\ ~(w = ring_0 f) /\ ~(jacobian_eq f (x,y,z) (u,v,w))
    ==> weierstrass_of_jacobian f (linked_add_finite f (x,y,z) (u,v,w)) =
        weierstrass_add (f,a,b) (weierstrass_of_jacobian f (x,y,z))
                                (weierstrass_of_jacobian f (u,v,w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `linked_add_finite (f:A ring) (x,y,z) (u,v,w) =
    linked_sign_pair f (jacobian_add_unexceptional (f,a,b) (x,y,z) (u,v,w))` SUBST1_TAC THENL
   [MATCH_MP_TAC LINKED_ADD_REFLECT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `weierstrass_of_jacobian (f:A ring) (jacobian_add_unexceptional (f,a,b) (x,y,z) (u,v,w))` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[jacobian_add_unexceptional;LET_DEF;LET_END_DEF] THEN
    MATCH_MP_TAC LINKED_ADD_SIGN_DECODE THEN ASM_REWRITE_TAC[jacobian_point] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[jacobian_point]) THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC THEN ASM_MESON_TAC[];
    MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL THEN ASM_REWRITE_TAC[]]);;

let LINKED_ADD_SELECTED = prove
 (`!x y z u v w. let f = integer_mod_ring p_384 in
    jacobian_point f (x,y,z) /\ jacobian_point f (u,v,w) /\
    ~(z = ring_0 f) /\ ~(w = ring_0 f) /\
    ~(ring_mul f x (ring_pow f w 2) = ring_mul f u (ring_pow f z 2))
    ==> weierstrass_of_jacobian f (linked_add_finite f (x,y,z) (u,v,w)) =
        weierstrass_add (f,ring_neg f (ring_of_num f 3),ring_of_num f b_384)
          (weierstrass_of_jacobian f (x,y,z)) (weierstrass_of_jacobian f (u,v,w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC LINKED_ADD_CHORD_GROUP THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING;PRIME_P384;INTEGER_MOD_RING_CHAR;RING_NEG;RING_OF_NUM;jacobian_eq] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN RING_CARRIER_TAC);;

let LINKED_ADD_INFINITY = prove
 (`!(f:A ring) a b x y z u v.
    weierstrass_add (f,a,b) (weierstrass_of_jacobian f (u,v,ring_0 f)) (weierstrass_of_jacobian f (x,y,z)) =
      weierstrass_of_jacobian f (x,y,z) /\
    weierstrass_add (f,a,b) (weierstrass_of_jacobian f (x,y,z)) (weierstrass_of_jacobian f (u,v,ring_0 f)) =
      weierstrass_of_jacobian f (x,y,z)`,
  REWRITE_TAC[weierstrass_of_jacobian;weierstrass_add]);;

let LINKED_ADD_EQUAL = prove
 (`!(f:A ring) x y z u v w. field f /\ jacobian_point f (x,y,z) /\ jacobian_point f (u,v,w) /\
     ~(z = ring_0 f) /\ ~(w = ring_0 f) /\
     ring_mul f x (ring_pow f w 2) = ring_mul f u (ring_pow f z 2) /\
     ring_mul f y (ring_pow f w 3) = ring_mul f v (ring_pow f z 3)
     ==> weierstrass_of_jacobian f (x,y,z) = weierstrass_of_jacobian f (u,v,w)`,
   REPEAT GEN_TAC THEN REWRITE_TAC[jacobian_point] THEN STRIP_TAC THEN
   ASM_REWRITE_TAC[weierstrass_of_jacobian;option_INJ;PAIR_EQ] THEN FIELD_TAC);;

let LINKED_ADD_OPPOSITE = prove
 (`!(f:A ring) a b x y z u v w. field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
     a IN ring_carrier f /\ b IN ring_carrier f /\ jacobian_point f (x,y,z) /\ jacobian_point f (u,v,w) /\
     ~(z = ring_0 f) /\ ~(w = ring_0 f) /\
     ring_mul f x (ring_pow f w 2) = ring_mul f u (ring_pow f z 2) /\
     ~(ring_mul f y (ring_pow f w 3) = ring_mul f v (ring_pow f z 3))
     ==> weierstrass_add (f,a,b) (weierstrass_of_jacobian f (x,y,z)) (weierstrass_of_jacobian f (u,v,w)) = NONE`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`;`a:A`;`b:A`;`(x:A,y:A,z:A)`;`(u:A,v:A,w:A)`]
      WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL) THEN
  ASM_REWRITE_TAC[jacobian_eq;jacobian_add_unexceptional;LET_DEF;LET_END_DEF;weierstrass_of_jacobian] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[jacobian_point]) THEN
  ASM_SIMP_TAC[RING_SUB_REFL;RING_MUL;RING_POW;RING_MUL_LZERO]);;

let P384_ODD_FIELD_HALF = prove
 (`!p t k j:int. p = &2*k + &1 /\
      (t = &2*j \/ t = &2*j + &1)
      ==> let y = if t = &2*j then j else j+k+ &1 in
          (&2*y == t) (mod p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INTEGER_TAC);;

let LINKED_ADD_CODING_HALF = prove
 (`!p t k j:int. p = &2*k + &1 /\ &0 <= t /\ t < p /\
      (t = &2*j \/ t = &2*j + &1)
      ==> let y = (if t = &2*j then t else t+p) div &2 in
          &0 <= y /\ y < p /\ (&2*y == t) (mod p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(if t = &2*j then t else t+p) div &2 =
                (if t = &2*j then j else j+k+ &1):int` SUBST1_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
    COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
    MP_TAC(SPECL [`p:int`;`t:int`;`k:int`;`j:int`] P384_ODD_FIELD_HALF) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ASM_MESON_TAC[]]);;

Hol_lib.check_axioms ();;
List.iter (fun t -> if hyp t<>[] || frees(concl t)<>[] then failwith "open theorem";print_thm t)
 [LINKED_ADD_REFLECT;LINKED_ADD_SIGN_DECODE;LINKED_ADD_CHORD_GROUP;LINKED_ADD_SELECTED;
  LINKED_ADD_INFINITY;LINKED_ADD_EQUAL;LINKED_ADD_OPPOSITE;P384_ODD_FIELD_HALF;LINKED_ADD_CODING_HALF];;
print_endline "P384_NATIVE_ADDITION_GROUP_CLOSED";;
