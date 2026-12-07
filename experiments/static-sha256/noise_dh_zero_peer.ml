(* An encoded peer that decodes to field zero gives a zero X25519 contribution
   for every private input, including high-bit aliases and the encoding of p. *)
let noise_dh_zero_pair = new_definition
 `noise_dh_zero_pair pq <=> pq=((1,0),(0,0)) \/ pq=((0,0),(0,0))`;;
let NOISE_DH_ZERO_INITIAL = prove
 (`!a b. noise_dh_zero_pair(dalek_rfc7748_step 0 (dalek_select_pair a b ((1,0),(0,1))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[noise_dh_zero_pair;dalek_select_pair] THEN
  COND_CASES_TAC THEN REWRITE_TAC[dalek_rfc7748_step;dalek_rfc_sub;LET_DEF;LET_END_DEF;FST;SND;PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let NOISE_DH_ZERO_CLOSED = prove
 (`!pq a b. noise_dh_zero_pair pq ==> noise_dh_zero_pair(dalek_rfc7748_step 0 (dalek_select_pair a b pq))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[noise_dh_zero_pair] THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[dalek_select_pair] THEN COND_CASES_TAC THEN
  REWRITE_TAC[dalek_rfc7748_step;dalek_rfc_sub;LET_DEF;LET_END_DEF;FST;SND;PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV);;
let NOISE_DH_ZERO_TRAJECTORY = prove
 (`!raw n. noise_dh_zero_pair(dalek_ladder_trajectory raw (dalek_rfc7748_step 0) ((1,0),(0,1)) (SUC n))`,
  GEN_TAC THEN INDUCT_TAC THEN ONCE_REWRITE_TAC[dalek_ladder_trajectory] THENL
   [REWRITE_TAC[dalek_ladder_trajectory;NOISE_DH_ZERO_INITIAL];
    MATCH_MP_TAC NOISE_DH_ZERO_CLOSED THEN ASM_REWRITE_TAC[]]);;
let NOISE_DH_ZERO_PEER = prove
 (`!seed peer:int256. (val peer MOD 2 EXP 255) MOD (2 EXP 255-19)=0 ==> x25519_rfc7748_value seed peer=0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`dalek_clamped_scalar seed`;`254`] NOISE_DH_ZERO_TRAJECTORY) THEN
  REWRITE_TAC[ARITH_RULE `SUC 254=255`;noise_dh_zero_pair;x25519_rfc7748_value;x25519_projective;LET_DEF;LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[FST;SND;MOD_0]);;
