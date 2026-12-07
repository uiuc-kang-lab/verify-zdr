(* The local residue formulas and HOL Light use the same projective coordinates.
   Swapping inputs commutes with differential addition at the fixed base. *)
let DALEK_STOCK_RFC_SUB = prove
 (`!x z. &(dalek_rfc_sub x z):int = (&x - &z) rem &p_25519`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_rfc_sub; GSYM P_25519] THEN
  SUBGOAL_THEN `z MOD p_25519 <= x MOD p_25519 + p_25519` ASSUME_TAC THENL
   [SUBGOAL_THEN `z MOD p_25519 < p_25519` MP_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ_LT;p_25519] THEN CONV_TAC NUM_REDUCE_CONV; ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE);;

let dalek_integer_pair = new_definition
 `dalek_integer_pair ((x,z),(u,w)) = ((&x:int,&z:int),(&u:int,&w:int))`;;

let DALEK_STOCK_STEP = prove
 (`!x z u w. dalek_integer_pair (dalek_rfc7748_step 9 ((x,z),(u,w))) =
     (montgomery_xzdouble curve25519 (&x,&z),
      montgomery_xzdiffadd curve25519 (&9,&1) (&u,&w) (&x,&z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_rfc7748_step; LET_DEF; LET_END_DEF;
    dalek_integer_pair; montgomery_xzdouble; montgomery_xzdiffadd; curve25519;
    INTEGER_MOD_RING_CLAUSES; A_25519; GSYM P_25519; PAIR_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_POW; DALEK_STOCK_RFC_SUB] THEN
  REPEAT CONJ_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN CONV_TAC INT_RING);;

let DALEK_STOCK_DIFF_SYM = prove
 (`!x z u w:int. montgomery_xzdiffadd curve25519 (&9,&1) (u,w) (x,z) =
                   montgomery_xzdiffadd curve25519 (&9,&1) (x,z) (u,w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[montgomery_xzdiffadd; curve25519;
    INTEGER_MOD_RING_CLAUSES; PAIR_EQ] THEN
  CONJ_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN CONV_TAC INT_RING);;

let DALEK_STOCK_ORIENTED_STEP = prove
 (`!prev b pq. dalek_select_pair F b
     (dalek_integer_pair (dalek_rfc7748_step 9 (dalek_select_pair prev b pq))) =
     x25519_ladderstep b (&9,&1) (dalek_select_pair F prev (dalek_integer_pair pq))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`;`z:num`;`u:num`;`w:num`] THEN
  BOOL_CASES_TAC `prev:bool` THEN BOOL_CASES_TAC `b:bool` THEN
  ASM_REWRITE_TAC[dalek_select_pair; FST; SND; DALEK_STOCK_STEP;
                  dalek_integer_pair; x25519_ladderstep; PAIR_EQ] THEN
  REWRITE_TAC[DALEK_STOCK_DIFF_SYM]);;
