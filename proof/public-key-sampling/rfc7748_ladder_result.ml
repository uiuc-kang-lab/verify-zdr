let DALEK_STOCK_STEP_BOUNDS = prove
 (`!pq. FST(FST(dalek_rfc7748_step 9 pq)) < p_25519 /\
         SND(FST(dalek_rfc7748_step 9 pq)) < p_25519`,
  REWRITE_TAC[FORALL_PAIR_THM; dalek_rfc7748_step; LET_DEF; LET_END_DEF;
              FST; SND; GSYM P_25519; MOD_LT_EQ_LT; p_25519] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let DALEK_STOCK_FINAL_BOUNDS = prove
 (`!raw:int256. FST(x25519_projective raw (word 9)) < p_25519 /\
              SND(x25519_projective raw (word 9)) < p_25519`,
  GEN_TAC THEN REWRITE_TAC[x25519_projective; LET_DEF; LET_END_DEF;
    VAL_WORD; DIMINDEX_256] THEN CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ARITH_RULE `255 = SUC 254`; dalek_ladder_trajectory; DALEK_STOCK_STEP_BOUNDS]);;

let DALEK_STOCK_AFFINE = prove
 (`!n x z u w.
      x < p_25519 /\ z < p_25519 /\
      x25519_ladder n (&9,&1) = ((&x,&z),(&u,&w))
      ==> purex25519(n,9) =
       (if z MOD p_25519 = 0 then 0
        else (x * inverse_mod p_25519 z) MOD p_25519)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(9 MOD p_25519 = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_SIMP_TAC[purex25519_def; FST; LET_DEF; LET_END_DEF; INT_OF_NUM_REM;
               NUM_OF_INT_OF_NUM; MOD_LT]);;

let DALEK_STOCK_PROJECTIVE_BASE = prove
 (`!raw:int256. x25519_projective raw (word 9) =
     FST(dalek_ladder_trajectory (dalek_clamped_scalar raw) (dalek_rfc7748_step 9)
                                ((1,0),(9,1)) 255)`,
  GEN_TAC THEN REWRITE_TAC[x25519_projective; LET_DEF; LET_END_DEF; VAL_WORD; DIMINDEX_256] THEN
  CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN REFL_TAC);;

let DALEK_STOCK_AFFINE_PAIR = prove
 (`!n pq. FST(FST pq) < p_25519 /\ SND(FST pq) < p_25519 /\
      x25519_ladder n (&9,&1) = dalek_integer_pair pq
      ==> purex25519(n,9) = (if SND(FST pq) MOD p_25519=0 then 0
        else (FST(FST pq)*inverse_mod p_25519 (SND(FST pq))) MOD p_25519)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; dalek_integer_pair; DALEK_STOCK_AFFINE]);;

let DALEK_RFC7748_FIXED_BASE_INTEROP = prove
 (`!raw:int256. x25519_rfc7748_value raw (word 9) = rfcx25519(val raw,9)`,
  let trail=`dalek_ladder_trajectory (dalek_clamped_scalar raw) (dalek_rfc7748_step 9)
                                  ((1,0),(9,1)) 255` in
  GEN_TAC THEN
  REWRITE_TAC[x25519_rfc7748_value; DALEK_STOCK_PROJECTIVE_BASE; GSYM P_25519; rfcx25519;
    NUM_REDUCE_CONV `9 MOD 2 EXP 255`; GSYM EDWARDS_FIXED_CLAMP_VALUE] THEN
  MATCH_MP_TAC EQ_SYM THEN MATCH_MP_TAC(SPECL [`val(dalek_clamped_scalar raw)`;trail] DALEK_STOCK_AFFINE_PAIR) THEN
  REWRITE_TAC[GSYM DALEK_STOCK_TRAJECTORY_LAST; GSYM DALEK_STOCK_PROJECTIVE_BASE;
              DALEK_STOCK_FINAL_BOUNDS]);;

let DALEK_FIXED_BASE_NONZERO = prove
 (`!raw:int256. ~(x25519_rfc7748_value raw (word 9) = 0)`,
  REWRITE_TAC[DALEK_RFC7748_FIXED_BASE_INTEROP; RFCX25519_BASE_NONZERO]);;

(* The same two scalar residue tests govern the candidate's 32 public bytes. *)
let DALEK_FIXED_BASE_ENCODED_REMAINDERS = prove
 (`!s t:int256.
      let i = (val s MOD 2 EXP 254) DIV 8 in
      let j = (val t MOD 2 EXP 254) DIV 8 in
      (bytelist_of_num 32 (x25519_rfc7748_value s (word 9)) =
       bytelist_of_num 32 (x25519_rfc7748_value t (word 9)) <=>
       (2 EXP 251+i) MOD n_25519 = (2 EXP 251+j) MOD n_25519 \/
       ((2 EXP 251+i)+(2 EXP 251+j)) MOD n_25519 = 0)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`val(s:int256)`;`val(t:int256)`]
                                 RFC7748_RAW_FIXED_BASE_REMAINDERS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; DALEK_RFC7748_FIXED_BASE_INTEROP;
              RFC7748_FIXED_BASE_BYTE_EQUALITY]);;
