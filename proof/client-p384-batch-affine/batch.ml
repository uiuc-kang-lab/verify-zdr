(* Forward recursion builds nonzero prefixes. The return stack implements
   the descending pass over the saved prefixes and original Z values. *)
let linked_batch_unwind = new_recursive_definition list_RECURSION
 `(linked_batch_unwind (f:A ring) [] s = (ring_inv f s,[])) /\
  (linked_batch_unwind f (CONS z zs) s =
     if z = ring_0 f then
       let t = linked_batch_unwind f zs s in (FST t,CONS (ring_0 f) (SND t))
     else
       let t = linked_batch_unwind f zs (ring_mul f s z) in
       (ring_mul f (FST t) z,CONS (ring_mul f s (FST t)) (SND t)))`;;

let LINKED_BATCH_REVERSE_STEP = prove
 (`!(f:A ring) s z. field f /\ s IN ring_carrier f /\ z IN ring_carrier f /\
     ~(s = ring_0 f) /\ ~(z = ring_0 f)
     ==> ~(ring_mul f s z = ring_0 f) /\
         ring_mul f (ring_inv f (ring_mul f s z)) z = ring_inv f s /\
         ring_mul f s (ring_inv f (ring_mul f s z)) = ring_inv f z`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LINKED_BATCH_ALL_RECIPROCALS = prove
 (`!(f:A ring) zs s. field f /\ ALL (\z. z IN ring_carrier f) zs /\
      s IN ring_carrier f /\ ~(s = ring_0 f)
      ==> linked_batch_unwind f zs s =
          (ring_inv f s,MAP (\z. if z = ring_0 f then ring_0 f else ring_inv f z) zs)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[linked_batch_unwind;MAP;ALL] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[LET_DEF;LET_END_DEF;LINKED_BATCH_REVERSE_STEP;RING_MUL] THEN
  ASM_MESON_TAC[LINKED_BATCH_REVERSE_STEP;RING_MUL;FST;SND]);;

let LINKED_BATCH_DOUBLE_ENCODE = prove
 (`!(f:A ring) r s. field f /\ r IN ring_carrier f /\ s IN ring_carrier f /\
     ~(r = ring_0 f) /\ ~(s = ring_0 f)
     ==> ring_mul f (ring_mul f (ring_inv f (ring_mul f r s)) r) r =
         ring_mul f r (ring_inv f s)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LINKED_BATCH_MONT_PRODUCT = prove
 (`!(f:A ring) r x y. field f /\ r IN ring_carrier f /\ x IN ring_carrier f /\
      y IN ring_carrier f /\ ~(r = ring_0 f) ==>
      ring_div f (ring_mul f (ring_mul f r x) (ring_mul f r y)) r =
      ring_mul f r (ring_mul f x y)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LINKED_BATCH_AFFINE = prove
 (`!(f:A ring) x y z. field f /\ jacobian_point f (x,y,z) ==>
    (if z = ring_0 f then weierstrass_of_jacobian f (x,y,z)
     else
      let t = ring_pow f (ring_inv f z) 2 in
      weierstrass_of_jacobian f (ring_mul f x t,
             ring_mul f y (ring_mul f t (ring_inv f z)),ring_1 f)) =
    weierstrass_of_jacobian f (x,y,z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jacobian_point] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[weierstrass_of_jacobian;FIELD_NONTRIVIAL;LET_DEF;LET_END_DEF;option_INJ;PAIR_EQ] THEN
  FIELD_TAC);;

let LINKED_BATCH_P384_RADIX = prove
 (`field (integer_mod_ring p_384) /\
    ~(ring_of_num (integer_mod_ring p_384) (2 EXP 384) = ring_0 (integer_mod_ring p_384))`,
  REWRITE_TAC[FIELD_INTEGER_MOD_RING;PRIME_P384;INTEGER_MOD_RING_OF_NUM;INTEGER_MOD_RING;p_384] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

List.iter (fun th -> if hyp th<>[] || frees(concl th)<>[] then failwith "open batch theorem"; print_thm th)
 [LINKED_BATCH_REVERSE_STEP;LINKED_BATCH_ALL_RECIPROCALS;LINKED_BATCH_DOUBLE_ENCODE;
  LINKED_BATCH_MONT_PRODUCT;LINKED_BATCH_AFFINE;LINKED_BATCH_P384_RADIX];;
Hol_lib.check_axioms ();;
print_endline "P384_BATCH_AFFINE_CLOSED";;
