(* Coefficients in the Montgomery ladder's abstract group invariant. Each
   double/add takes the actual native swap choice, doubles the selected first
   coefficient, and adds the pair. Field-operation correctness is separate. *)
let dalek_index_pair = new_definition
 `dalek_index_pair k b = if b then (k+1,k) else (k,k+1)`;;

let dalek_ladder_indices = new_recursive_definition num_RECURSION
 `(dalek_ladder_indices (raw:int256) 0 = ((0,1),F)) /\
  (dalek_ladder_indices raw (SUC j) =
     let t = dalek_ladder_indices raw j in
     let b = bit (254-j) raw in
     let x = if SND t <=> b then FST(FST t) else SND(FST t) in
     ((2*x,FST(FST t)+SND(FST t)),b))`;;

let DALEK_PREFIX_STEP = prove
 (`!raw:int256. !i. val raw DIV 2 EXP i =
     2*(val raw DIV 2 EXP(i+1)) + bitval(bit i raw)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIT_VAL;BITVAL_ODD;EXP_ADD;EXP_1;GSYM DIV_DIV] THEN ARITH_TAC);;

let DALEK_LADDER_PREFIX_INVARIANT = prove
 (`!raw:int256. val raw < 2 EXP 255 ==> !j. j<=255 ==>
    FST(dalek_ladder_indices raw j) =
      dalek_index_pair (val raw DIV 2 EXP(255-j)) (SND(dalek_ladder_indices raw j))`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[dalek_ladder_indices;dalek_index_pair;FST;SND;SUB_0;DIV_LT] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP (TAUT `(p ==> q) ==> p ==> q`)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    REWRITE_TAC[dalek_ladder_indices;LET_DEF;LET_END_DEF;FST;SND] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `255-j = (254-j)+1 /\ 255-SUC j = 254-j` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`raw:int256`;`254-j`] DALEK_PREFIX_STEP) THEN
    BOOL_CASES_TAC `bit (254-j) (raw:int256)` THEN BOOL_CASES_TAC `SND(dalek_ladder_indices raw j)` THEN
    ASM_REWRITE_TAC[dalek_index_pair;BITVAL_CLAUSES;FST;SND;PAIR_EQ] THEN ARITH_TAC]);;

let DALEK_LADDER_CLAMPED_COEFFICIENT = prove
 (`!seed. dalek_ladder_indices (dalek_clamped_scalar seed) 255 =
          ((val(dalek_clamped_scalar seed),val(dalek_clamped_scalar seed)+1),F)`,
  GEN_TAC THEN ABBREV_TAC `raw = dalek_clamped_scalar seed` THEN
  SUBGOAL_THEN `~bit 255 (raw:int256) /\ ~bit 0 raw` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "raw" THEN REWRITE_TAC[DALEK_CLAMPED_ENDPOINTS];ALL_TAC] THEN
  SUBGOAL_THEN `val(raw:int256) < 2 EXP 255` ASSUME_TAC THENL
   [MP_TAC(ISPEC `raw:int256` VAL_BOUND) THEN
    UNDISCH_TAC `~bit 255 (raw:int256)` THEN REWRITE_TAC[BIT_VAL_MOD;DIMINDEX_256] THEN
    REWRITE_TAC[ARITH_RULE `255+1=256`;GSYM DIMINDEX_256;VAL_MOD_REFL] THEN ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPEC `255` (MATCH_MP (SPEC `raw:int256` DALEK_LADDER_PREFIX_INVARIANT)
                               (ASSUME `val(raw:int256)<2 EXP 255`))) THEN
  SUBGOAL_THEN `SND(dalek_ladder_indices raw 255) <=> F` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [ARITH_RULE `255=SUC 254`] THEN
    ASM_REWRITE_TAC[dalek_ladder_indices;LET_DEF;LET_END_DEF;SND;SUB_REFL];ALL_TAC] THEN
  ASM_REWRITE_TAC[LE_REFL;SUB_REFL;EXP;DIV_1;dalek_index_pair] THEN
  DISCH_TAC THEN MATCH_MP_TAC (prove
    (`!t:A#B. !a b. FST t = a /\ SND t = b ==> t = (a,b)`,
     REWRITE_TAC[FORALL_PAIR_THM;FST;SND;PAIR_EQ])) THEN ASM_REWRITE_TAC[]);;
