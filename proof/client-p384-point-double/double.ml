(* The terms below use ordinary field elements after decoding one Montgomery
   factor from each stored coordinate. *)
let linked_jacobian_double = new_definition
 `linked_jacobian_double (f:A ring) x y z hat =
    let t = if hat then
               ring_sub f (ring_mul f (ring_of_num f 3) (ring_pow f x 2)) (ring_of_num f 3)
            else ring_mul f (ring_of_num f 3)
                   (ring_mul f (ring_add f x (ring_pow f z 2))
                               (ring_sub f x (ring_pow f z 2))) in
    let v = ring_mul f (ring_of_num f 4) (ring_mul f x (ring_pow f y 2)) in
    let xo = ring_sub f (ring_pow f t 2) (ring_mul f (ring_of_num f 2) v) in
    (xo,ring_sub f (ring_mul f t (ring_sub f v xo))
                   (ring_mul f (ring_of_num f 8) (ring_pow f y 4)),
        ring_mul f (ring_of_num f 2) (if hat then y else ring_mul f y z))`;;

let LINKED_P384_DOUBLE_FORMULA = prove
 (`!(f:A ring) x y z hat b.
    field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
    (hat ==> z = ring_1 f)
    ==> linked_jacobian_double f x y z hat =
        jacobian_double_unexceptional (f,ring_neg f (ring_of_num f 3),b) (x,y,z)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `hat:bool` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[linked_jacobian_double;jacobian_double_unexceptional;LET_DEF;LET_END_DEF;PAIR_EQ] THEN
  FIELD_TAC);;

let LINKED_P384_DOUBLE_GROUP = prove
 (`!(f:A ring) x y z hat b.
    field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\ b IN ring_carrier f /\
    x IN ring_carrier f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
    (hat ==> z = ring_1 f)
    ==> weierstrass_of_jacobian f (linked_jacobian_double f x y z hat) =
        weierstrass_add (f,ring_neg f (ring_of_num f 3),b)
          (weierstrass_of_jacobian f (x,y,z)) (weierstrass_of_jacobian f (x,y,z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `linked_jacobian_double (f:A ring) x y z hat =
     jacobian_double_unexceptional (f,ring_neg f (ring_of_num f 3),b) (x,y,z)` SUBST1_TAC THENL
   [MATCH_MP_TAC LINKED_P384_DOUBLE_FORMULA THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL THEN
    ASM_SIMP_TAC[jacobian_point;RING_NEG;RING_OF_NUM]]);;

let LINKED_P384_DOUBLE_INFINITY = prove
 (`!(f:A ring) b x y ox oy.
    weierstrass_of_jacobian f (ox,oy,ring_0 f) =
    weierstrass_add (f,ring_neg f (ring_of_num f 3),b)
        (weierstrass_of_jacobian f (x,y,ring_0 f)) (weierstrass_of_jacobian f (x,y,ring_0 f))`,
  REWRITE_TAC[weierstrass_of_jacobian;weierstrass_add]);;

let LINKED_P384_DOUBLE_SELECTED = prove
 (`!x y z hat. let f = integer_mod_ring p_384 in
    x IN ring_carrier f /\ y IN ring_carrier f /\ z IN ring_carrier f /\ (hat ==> z = ring_1 f)
    ==> weierstrass_of_jacobian f (linked_jacobian_double f x y z hat) =
        weierstrass_add (f,ring_neg f (ring_of_num f 3),ring_of_num f b_384)
          (weierstrass_of_jacobian f (x,y,z)) (weierstrass_of_jacobian f (x,y,z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC LINKED_P384_DOUBLE_GROUP THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING;PRIME_P384;INTEGER_MOD_RING_CHAR;RING_OF_NUM] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

List.iter (fun th -> if hyp th<>[] || frees(concl th)<>[] then failwith "open doubling theorem"; print_thm th)
 [LINKED_P384_DOUBLE_FORMULA;LINKED_P384_DOUBLE_GROUP;LINKED_P384_DOUBLE_INFINITY;LINKED_P384_DOUBLE_SELECTED];;
Hol_lib.check_axioms ();;
print_endline "P384_DOUBLE_GROUP_CLOSED";;
