(* The ring formulas below are the standard HOL Light projective Edwards
   operations specialized to the field and coefficient of Edwards25519. *)
let EDWARDS_NATIVE_PARAMETERS = prove
 (`edwards_add_modulus = &p_25519 /\ edwards_table_d=d_25519 /\
     (&e_25519:int) = (-- &1) rem (&p_25519)`,
  REWRITE_TAC[edwards_add_modulus;edwards_table_d;d_25519;e_25519;p_25519] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INT_RED_CONV)));;
let EDWARDS_NATIVE_EXPROJADD4 = prove
 (`!p q. edwards_extended_add4 (&edwards_table_d) p q = edwards_exprojadd4 edwards25519 p q`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards25519;edwards_extended_add4;edwards_exprojadd4;edwards_exprojadd;
   LET_DEF;LET_END_DEF;PAIR_EQ;INTEGER_MOD_RING_CLAUSES;EDWARDS_NATIVE_PARAMETERS] THEN
  REPEAT GEN_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING);;
let EDWARDS_NATIVE_PREXPROJDOUBLE = prove
 (`!p. edwards_extended_double p = edwards_prexprojdouble edwards25519 p`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards25519;edwards_extended_double;edwards_prexprojdouble;
   LET_DEF;LET_END_DEF;PAIR_EQ;INTEGER_MOD_RING_CLAUSES;EDWARDS_NATIVE_PARAMETERS] THEN
  REPEAT GEN_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING);;
let EDWARDS_NATIVE_GROUP_PARAMETERS = prove
 (`field(integer_mod_ring p_25519) /\ ~(ring_char(integer_mod_ring p_25519)=2) /\
   &e_25519 IN ring_carrier(integer_mod_ring p_25519) /\ &d_25519 IN ring_carrier(integer_mod_ring p_25519) /\
   edwards_nonsingular(integer_mod_ring p_25519,&e_25519,&d_25519)`,
  REWRITE_TAC[FIELD_INTEGER_MOD_RING;PRIME_P25519;INTEGER_MOD_RING_CHAR;EDWARDS_NONSINGULAR_25519;
    IN_INTEGER_MOD_RING_CARRIER;e_25519;d_25519;p_25519] THEN CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INT_RED_CONV)));;
let EDWARDS_NATIVE_GROUP_ADD = prove
 (`!a b p q. a IN group_carrier edwards25519_group /\ b IN group_carrier edwards25519_group /\
     exprojective (integer_mod_ring p_25519) a p /\ exprojective (integer_mod_ring p_25519) b q ==>
     exprojective (integer_mod_ring p_25519) (group_mul edwards25519_group a b)
       (edwards_extended_add4 (&edwards_table_d) p q)`,
  REWRITE_TAC[FORALL_PAIR_THM;EDWARDS_NATIVE_EXPROJADD4;edwards25519;EDWARDS25519_GROUP;IN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC EDWARDS_EXPROJADD4 THEN ASM_REWRITE_TAC[EDWARDS_NATIVE_GROUP_PARAMETERS]);;
let EDWARDS_NATIVE_GROUP_DOUBLE = prove
 (`!a x y z t. a IN group_carrier edwards25519_group /\
     exprojective (integer_mod_ring p_25519) a (x,y,z,t) ==>
     exprojective (integer_mod_ring p_25519) (group_mul edwards25519_group a a) (edwards_extended_double(x,y,z))`,
  REWRITE_TAC[FORALL_PAIR_THM;EDWARDS_NATIVE_PREXPROJDOUBLE;edwards25519;EDWARDS25519_GROUP;IN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC EDWARDS_PREXPROJDOUBLE THEN ASM_REWRITE_TAC[EDWARDS_NATIVE_GROUP_PARAMETERS] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MATCH_MP EXPROJECTIVE_PROJECTIVE (CONJUNCT1 EDWARDS_NATIVE_GROUP_PARAMETERS)]) THEN MESON_TAC[]);;
