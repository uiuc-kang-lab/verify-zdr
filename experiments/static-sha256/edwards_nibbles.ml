(* Before the signed recoding loop, the caller extracts both nibbles of
   each scalar byte into the 64-byte work array. *)
let edwards_scalar_nibble = new_definition
 `edwards_scalar_nibble (raw:int256) i = val(word_subword raw (4*i,4):byte)`;;
let EDWARDS_SCALAR_NIBBLE_BOUND = prove
 (`!raw i. edwards_scalar_nibble raw i<16`,
  REWRITE_TAC[edwards_scalar_nibble;VAL_WORD_SUBWORD;DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT GEN_TAC THEN SIMP_TAC[MOD_LT_EQ;ARITH]);;
let EDWARDS_NIBBLE_POINTER = prove
 (`!sp:int64. aligned 16 sp ==>
    word_or (word_add sp (word 1280)) (word 1) = word_add sp (word 1281)`,
  GEN_TAC THEN DISCH_TAC THEN TRANS_TAC EQ_TRANS `word_add (word_add sp (word 1280)) (word 1):int64` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[WORD_ADD_OR_EQ;WORD_AND_1] THEN
    SUBGOAL_THEN `aligned 2 (word_add sp (word 1280):int64)` MP_TAC THENL
     [MATCH_MP_TAC (MATCH_MP (ISPECL [`2`;`16`;`word_add sp (word 1280):int64`] ALIGNED_WORD_WEAKEN)
        (EQT_ELIM(NUM_DIVIDES_CONV `2 divides 16`))) THEN ALIGNED_WORD_TAC;
      REWRITE_TAC[aligned;DIVIDES_2;BIT_LSB;GSYM NOT_EVEN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH]]);;
let CANDIDATE_EDWARDS_SCALAR_NIBBLES = prove
  (`!pc sp seed (raw:int256). aligned 16 sp /\
       ALLPAIRS nonoverlapping [(word_add sp (word 1280),64)] [(word pc,1556);(seed,32)]
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+48) /\
            read SP s=sp /\ read X20 s=seed /\ read(memory :> bytes256 seed) s=raw)
       (\s. read PC s=word(pc+700) /\ read X9 s=word_add sp (word 1281) /\ read X10 s=word 63 /\
            read X8 s=word(edwards_scalar_nibble raw 0) /\
            (!i. i<64 ==> read(memory :> bytes8(word_add sp (word(1280+i)))) s=word(edwards_scalar_nibble raw i)))
       (MAYCHANGE [PC;X8;X9;X10;X11;X12] ,, MAYCHANGE [memory :> bytes(word_add sp (word 1280),64)] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY MEMORY_SPLIT_TAC (0--4) THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--163) THEN
    ENSURES_FINAL_STATE_TAC THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    ASM_SIMP_TAC[EDWARDS_NIBBLE_POINTER;edwards_scalar_nibble;WORD_VAL;GSYM word_zx] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[WORD_VAL;WORD_ZX_TRIVIAL] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;
