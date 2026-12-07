(* Match the native Montgomery ladder at any nonzero canonical peer coordinate. *)
let DALEK_PEER_STEP = prove
 (`!q x z u w. dalek_integer_pair (dalek_rfc7748_step q ((x,z),(u,w))) =
     (montgomery_xzdouble curve25519 (&x,&z),
      montgomery_xzdiffadd curve25519 (&q,&1) (&u,&w) (&x,&z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_rfc7748_step; LET_DEF; LET_END_DEF;
    dalek_integer_pair; montgomery_xzdouble; montgomery_xzdiffadd; curve25519;
    INTEGER_MOD_RING_CLAUSES; A_25519; GSYM P_25519; PAIR_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_POW; DALEK_STOCK_RFC_SUB] THEN
  REPEAT CONJ_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN CONV_TAC INT_RING);;

let DALEK_PEER_DIFF_SYM = prove
 (`!q:num. !x z u w:int. montgomery_xzdiffadd curve25519 (&q,&1) (u,w) (x,z) =
                   montgomery_xzdiffadd curve25519 (&q,&1) (x,z) (u,w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[montgomery_xzdiffadd; curve25519;
    INTEGER_MOD_RING_CLAUSES; PAIR_EQ] THEN
  CONJ_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN CONV_TAC INT_RING);;

let DALEK_PEER_ORIENTED_STEP = prove
 (`!q prev b pq. dalek_select_pair F b
     (dalek_integer_pair (dalek_rfc7748_step q (dalek_select_pair prev b pq))) =
     x25519_ladderstep b (&q,&1) (dalek_select_pair F prev (dalek_integer_pair pq))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`;`z:num`;`u:num`;`w:num`] THEN
  BOOL_CASES_TAC `prev:bool` THEN BOOL_CASES_TAC `b:bool` THEN
  ASM_REWRITE_TAC[dalek_select_pair; FST; SND; DALEK_PEER_STEP;
                  dalek_integer_pair; x25519_ladderstep; PAIR_EQ] THEN
  REWRITE_TAC[DALEK_PEER_DIFF_SYM]);;

let DALEK_PEER_LADDER_ZERO = prove
 (`!q. x25519_ladder 0 (&q,&1) = ((&1,&0),(&q,&1))`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [x25519_ladder] THEN REWRITE_TAC[]);;

let DALEK_PEER_LADDER_BIT = prove
 (`!q n b. ~(2*n + bitval b=0) ==>
      x25519_ladder (2*n+bitval b) (&q,&1) =
      x25519_ladderstep b (&q,&1) (x25519_ladder n (&q,&1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [x25519_ladder] THEN ASM_REWRITE_TAC[] THEN
  BOOL_CASES_TAC `b:bool` THEN
  ASM_SIMP_TAC[BITVAL_CLAUSES;DIV_MULT_ADD;MOD_MULT_ADD;DIV_MULT;MOD_MULT;
               ARITH;ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES]);;

let DALEK_PEER_PREFIX_SUCC = prove
 (`!q. !raw:int256. !j. 2 EXP 254 <= val raw /\ j<255 ==>
     x25519_ladder (val raw DIV 2 EXP(255-SUC j)) (&q,&1) =
     x25519_ladderstep (bit(254-j) raw) (&q,&1)
        (x25519_ladder (val raw DIV 2 EXP(255-j)) (&q,&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let idx = MATCH_MP (SPECL [`raw:int256`;`j:num`] DALEK_STOCK_PREFIX_INDEX)
    (ASSUME `j<255`) in
  let app = SPECL [`q:num`;`val(raw:int256) DIV 2 EXP(255-j)`;`bit(254-j) (raw:int256)`] DALEK_PEER_LADDER_BIT in
  MATCH_MP_TAC (REWRITE_RULE[GSYM idx] app) THEN
  SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ; NOT_LT] THEN
  TRANS_TAC LE_TRANS `2 EXP 254` THEN ASM_REWRITE_TAC[LE_EXP; ARITH] THEN ARITH_TAC);;

let DALEK_PEER_TRAJECTORY_FROM_ORIENTATION = prove
 (`!q. !diff:A#A->A#A. !repr:A#A->(int#int)#(int#int). !initial:A#A.
   repr initial = ((&1,&0),(&q,&1)) /\
   (!prev b pq. dalek_select_pair F b (repr(diff(dalek_select_pair prev b pq))) =
      x25519_ladderstep b (&q,&1) (dalek_select_pair F prev (repr pq)))
   ==> !raw:int256. 2 EXP 254 <= val raw /\ val raw < 2 EXP 255 ==>
      !j. j<=255 ==>
       dalek_select_pair F (dalek_previous_bit raw j)
         (repr(dalek_ladder_trajectory raw diff initial j)) =
       x25519_ladder (val raw DIV 2 EXP(255-j)) (&q,&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[dalek_previous_bit;dalek_select_pair;dalek_ladder_trajectory;
                 SUB_0;DIV_LT;DALEK_PEER_LADDER_ZERO];
    DISCH_TAC THEN
    SUBGOAL_THEN `j<255 /\ j<=255` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[DALEK_PREVIOUS_SUCC;dalek_ladder_trajectory;DALEK_PEER_PREFIX_SUCC]]);;


let DALEK_PEER_TRAJECTORY =
  let q=`q:num` in
  GEN q (MATCH_MP
    (ISPECL [q;`dalek_rfc7748_step q`;`dalek_integer_pair`;`((1,0),(q:num,1))`]
       DALEK_PEER_TRAJECTORY_FROM_ORIENTATION)
    (CONJ (prove(`dalek_integer_pair ((1,0),(q,1)) = ((&1:int,&0),(&q:int,&1))`,
                REWRITE_TAC[dalek_integer_pair]))
          (SPEC q DALEK_PEER_ORIENTED_STEP)));;

let DALEK_PEER_TRAJECTORY_LAST = prove
 (`!q. !seed:int256.
    dalek_integer_pair (dalek_ladder_trajectory (dalek_clamped_scalar seed)
       (dalek_rfc7748_step q) ((1,0),(q,1)) 255) =
    x25519_ladder (val(dalek_clamped_scalar seed)) (&q,&1)`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `seed:int256` DALEK_CLAMPED_ENDPOINTS) THEN STRIP_TAC THEN
  MP_TAC(SPEC `255` (MP (SPECL [`q:num`;`dalek_clamped_scalar seed`] DALEK_PEER_TRAJECTORY)
                      (SPEC `seed:int256` DALEK_STOCK_CLAMPED_RANGE))) THEN
  ASM_REWRITE_TAC[LE_REFL;dalek_previous_bit;SUB_REFL;ARITH_RULE `~(255=0)`;
                  EXP;DIV_1;dalek_select_pair]);;

let DALEK_PEER_STEP_BOUNDS = prove
 (`!q pq. FST(FST(dalek_rfc7748_step q pq)) < p_25519 /\
         SND(FST(dalek_rfc7748_step q pq)) < p_25519`,
  REWRITE_TAC[FORALL_PAIR_THM; dalek_rfc7748_step; LET_DEF; LET_END_DEF;
              FST; SND; GSYM P_25519; MOD_LT_EQ_LT; p_25519] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let DALEK_PEER_FINAL_BOUNDS = prove
 (`!seed:int256. !q. let pq = dalek_ladder_trajectory (dalek_clamped_scalar seed)
    (dalek_rfc7748_step q) ((1,0),(q,1)) 255 in
    FST(FST pq) < p_25519 /\ SND(FST pq) < p_25519`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; ARITH_RULE `255 = SUC 254`;
              dalek_ladder_trajectory; DALEK_PEER_STEP_BOUNDS]);;

let DALEK_PEER_AFFINE = prove
 (`!q n x z u w.
     ~(q MOD p_25519 = 0) /\ x < p_25519 /\ z < p_25519 /\
     x25519_ladder n (&q,&1) = ((&x,&z),(&u,&w))
     ==> purex25519(n,q) = (if z MOD p_25519=0 then 0
               else (x * inverse_mod p_25519 z) MOD p_25519)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[purex25519_def; FST; LET_DEF; LET_END_DEF; INT_OF_NUM_REM;
               NUM_OF_INT_OF_NUM; MOD_LT]);;

let DALEK_PEER_AFFINE_PAIR = prove
 (`!q n pq. ~(q MOD p_25519 = 0) /\ FST(FST pq) < p_25519 /\ SND(FST pq) < p_25519 /\
      x25519_ladder n (&q,&1) = dalek_integer_pair pq
      ==> purex25519(n,q) = (if SND(FST pq) MOD p_25519=0 then 0
        else (FST(FST pq)*inverse_mod p_25519 (SND(FST pq))) MOD p_25519)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; dalek_integer_pair; DALEK_PEER_AFFINE]);;

let DALEK_RFC7748_CANONICAL_PEER = prove
 (`!raw:int256. !q. 0 < q /\ q < p_25519
      ==> x25519_rfc7748_value raw (word q) = rfcx25519(val raw,q)`,
  let trail=`dalek_ladder_trajectory (dalek_clamped_scalar raw)
                   (dalek_rfc7748_step q) ((1,0),(q,1)) 255` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `q < 2 EXP 255 /\ q < 2 EXP 256 /\ ~(q=0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `q<p_25519` THEN REWRITE_TAC[p_25519] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[x25519_rfc7748_value; x25519_projective; LET_DEF; LET_END_DEF;
     GSYM P_25519; VAL_WORD; DIMINDEX_256; MOD_LT; rfcx25519; GSYM EDWARDS_FIXED_CLAMP_VALUE] THEN
  MATCH_MP_TAC EQ_SYM THEN
  MATCH_MP_TAC (SPECL [`q:num`;`val(dalek_clamped_scalar raw)`;trail] DALEK_PEER_AFFINE_PAIR) THEN
  ASM_SIMP_TAC[MOD_LT; GSYM DALEK_PEER_TRAJECTORY_LAST;
     REWRITE_RULE[LET_DEF; LET_END_DEF] DALEK_PEER_FINAL_BOUNDS]);;
