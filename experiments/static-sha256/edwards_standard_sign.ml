(* Preserve the concrete Edwards group element when the machine selects a
   negative Niels multiple, including the sign of the extended T coordinate. *)
let EDWARDS_NEG_EXPROJECTIVE = prove
 (`!(f:A ring) x y X Y Z T. field f /\ exprojective f (x,y)(X,Y,Z,T) ==>
      exprojective f (ring_neg f x,y) (ring_neg f X,Y,Z,ring_neg f T)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[EXPROJECTIVE_ALT] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG;RING_MUL_LNEG]);;
let EDWARDS_NATIVE_GROUP_NEG = prove
 (`!a p. exprojective(integer_mod_ring p_25519) a p ==>
    exprojective(integer_mod_ring p_25519) (group_inv edwards25519_group a)(edwards_extended_neg p)`,
  REWRITE_TAC[FORALL_PAIR_THM;EDWARDS25519_GROUP;edwards_neg;edwards_extended_neg;EDWARDS_NATIVE_PARAMETERS] THEN
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `integer_mod_ring p_25519`EDWARDS_NEG_EXPROJECTIVE) THEN
  REWRITE_TAC[EDWARDS_NATIVE_GROUP_PARAMETERS;INTEGER_MOD_RING_CLAUSES] THEN MESON_TAC[]);;
let EDWARDS_NATIVE_GROUP_ID = prove
 (`exprojective(integer_mod_ring p_25519) (group_id edwards25519_group) (&0,&1,&1,&0)`,
  REWRITE_TAC[EDWARDS25519_GROUP;edwards_0;exprojective;INTEGER_MOD_RING_CLAUSES;IN_INTEGER_MOD_RING_CARRIER;
    RING_DIV_1;p_25519] THEN CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INT_RED_CONV)));;
