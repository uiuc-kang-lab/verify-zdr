needs "arm/proofs/base.ml";;

(* The scalar-multiplication routine recodes 64 nibbles. Each loop step
   propagates the carry into the next byte and stores the centered digit. *)
let candidate_edwards_scalar_mul_mc = define_word_list "candidate_edwards_scalar_mul_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_EDWARDS_SCALAR_MUL_BIN")));;
let CANDIDATE_EDWARDS_SCALAR_EXEC = ARM_MK_EXEC_RULE candidate_edwards_scalar_mul_mc;;
let edwards_recode_digit = new_definition
 `edwards_recode_digit n:byte = word_sub (word n) (word(16*((n+8) DIV 16)))`;;
let EDWARDS_RECODE_SMALL = prove
 (`!n. n<17 ==>
   ival(edwards_recode_digit n) = &n - &16 * &((n+8) DIV 16) /\
   --(&8) <= ival(edwards_recode_digit n) /\ ival(edwards_recode_digit n) < &8 /\ (n+8) DIV 16 <= 1`,
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[edwards_recode_digit] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC INT_RED_CONV)));;
let EDWARDS_RECODE_VALUE = prove
 (`!n m. n<17 ==> ival(edwards_recode_digit n) + &16 * &(m+(n+8) DIV 16) = &(n+16*m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[EDWARDS_RECODE_SMALL;GSYM INT_OF_NUM_ADD;GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC);;
let CANDIDATE_EDWARDS_RECODE = prove
 (`!pc ptr prev n m j. n<17 /\ m<16 /\ j<63 /\ word_add prev (word 1) = ptr /\
    nonoverlapping (prev,2) (word pc,1556) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+700) /\
          read X8 s=word n /\ read X9 s=ptr /\ read X10 s=word(SUC j) /\ read(memory :> bytes8 ptr) s=word m)
     (\s. read PC s=word(pc+(if j=0 then 740 else 700)) /\ read X9 s=word_add ptr (word 1) /\
          read X10 s=word j /\ read X8 s=word(m+(n+8) DIV 16) /\
          read(memory :> bytes8 prev) s=edwards_recode_digit n /\ read(memory :> bytes8 ptr) s=word(m+(n+8) DIV 16))
     (MAYCHANGE [PC;X8;X9;X10;X11;X12;X13] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(prev,2)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN SUBST_ALL_TAC(SYM(ASSUME `word_add prev (word 1):int64=ptr`)) THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--10) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[edwards_recode_digit;GSYM WORD_ADD;ARITH_RULE `SUC j = j+1`] THEN
  SUBGOAL_THEN `word_sub (word(j+1)) (word 1):int64=word j` SUBST_ALL_TAC THENL [CONV_TAC WORD_RULE;ALL_TAC] THEN
  SUBGOAL_THEN `(word j:int64=word 0 <=> j=0)` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0;VAL_WORD;DIMINDEX_64] THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `j<63 ==> j<2 EXP 64`];ALL_TAC] THEN
  SUBGOAL_THEN `word_zx(word m:byte):int32=word m` ASSUME_TAC THENL
   [REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_8] THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `m<16 ==> m<2 EXP 8`];ALL_TAC] THEN
  SUBGOAL_THEN `val(word j:int64)=j` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `j<63 ==> j<2 EXP 64`];ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN UNDISCH_TAC `n<17` THEN SPEC_TAC(`n:num`,`n:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  ASM_CASES_TAC `j=0` THEN ASM_REWRITE_TAC[GSYM WORD_ADD;WORD_ADD_ASSOC_CONSTS;ADD_CLAUSES] THEN
  REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  UNDISCH_TAC `m<16` THEN SPEC_TAC(`m:num`,`m:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)));;
