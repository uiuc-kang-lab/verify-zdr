let DALEK_SCALAR_BYTE = prove
 (`!seed (raw:int256) j s. j < 32 /\ read (memory :> bytes256 seed) s = raw
      ==> read (memory :> bytes8(word_add seed (word j))) s = (word_subword raw (8*j,8):byte)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN
    `read (memory :> bytes(seed,32)) s = val(raw:int256)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check(is_eq o concl)) THEN
    REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256] THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_SUBWORD;DIMINDEX_8;ARITH_RULE `MIN 8 8 = 8`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[BYTES8_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ARITH_RULE `256=2 EXP (8*1)`;READ_BYTES_DIV;READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `j<32 ==> MIN (32-j) 1 = 1`]);;

let DALEK_SCALAR_BIT = prove
 (`!raw:int256. !i. bit (i MOD 8) (word_subword raw (8*(i DIV 8),8):byte) <=> bit i raw`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIT_WORD_SUBWORD;DIMINDEX_8;ARITH_RULE `MIN 8 8 = 8`;
    MOD_LT_EQ;ARITH;ARITH_RULE `8*(i DIV 8) + i MOD 8 = i`]);;

let DALEK_INDEX_OPERATIONS = prove
 (`!i. i < 256 ==> val(word(i+1):int64) = i+1 /\ val(word i:int64) = i /\
      word_sub (word(i+1):int64) (word 1) = word i /\
      word_ushr (word i:int64) 3 = word(i DIV 8) /\
      word_and (word i:int64) (word 7) = word(i MOD 8)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `i<256 ==> i+1<2 EXP 64`];
    ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `i<256 ==> i<2 EXP 64`];
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
    REWRITE_TAC[word_ushr;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<256 ==> i<2 EXP 64`;ARITH];
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [ARITH_RULE `7 = 2 EXP 3 - 1`] THEN
    ASM_SIMP_TAC[WORD_AND_MASK_WORD;VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `i<256 ==> i<18446744073709551616`;ARITH]]);;

(* After the first iteration the iterator is inlined. Decrement its exclusive
   upper bound, fetch the corresponding little-endian scalar bit, and compute
   the swap choice as previous bit XOR current bit. *)
let CANDIDATE_DALEK_LADDER_BIT = prove
 (`!pc sp seed (raw:int256) i prev.
    i<256 /\ aligned 16 sp /\ nonoverlapping (sp,352) (word pc,716) /\
    nonoverlapping (sp,352) (seed,32)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+196) /\
          read SP s = sp /\ read X29 s = word_add sp (word 256) /\ read X0 s = word(bitval prev) /\
          read (memory :> bytes64(word_add sp (word 216))) s = word 0 /\
          read (memory :> bytes64(word_add sp (word 224))) s = word(i+1) /\
          read (memory :> bytes64(word_add sp (word 208))) s = seed /\
          read (memory :> bytes256 seed) s = raw)
     (\s. read PC s = word(pc+880) /\ read X30 s = word(pc+260) /\ read SP s = sp /\
          read X0 s = word(bitval(~(prev <=> bit i raw))) /\ read X23 s = word(bitval(bit i raw)) /\
          read X20 s = word 0 /\ read (memory :> bytes64(word_add sp (word 224))) s = word i)
     (MAYCHANGE [PC;X0;X8;X9;X10;X20;X23;X30] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes64(word_add sp (word 224))] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  MP_TAC(SPEC `i:num` DALEK_INDEX_OPERATIONS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP DALEK_LADDER_LOADED) THEN
  MP_TAC(SPECL [`seed:int64`;`raw:int256`;`i DIV 8`;`s0:armstate`] DALEK_SCALAR_BYTE) THEN
  ASM_SIMP_TAC[ARITH_RULE `i<256 ==> i DIV 8 < 32`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(i+1<=0) /\ i+1<257 /\ ~(257<=i+1) /\ ~(i+1<1)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_LADDER_EXEC (1--16) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM DALEK_SCALAR_BIT] THEN
  ABBREV_TAC `b:byte = word_subword (raw:int256) (8*(i DIV 8),8)` THEN
  MP_TAC(ARITH_RULE `i MOD 8 = 0 \/ i MOD 8 = 1 \/ i MOD 8 = 2 \/ i MOD 8 = 3 \/
                     i MOD 8 = 4 \/ i MOD 8 = 5 \/ i MOD 8 = 6 \/ i MOD 8 = 7`) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[word_jushr] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  BOOL_CASES_TAC `prev:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;
