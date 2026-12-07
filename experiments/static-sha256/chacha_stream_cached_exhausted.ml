let CHACHA20_CACHE_EXHAUSTED_BUDGET = prove
 (`!n c ctr. val(c:byte)<64 /\ n<2 EXP 63 /\ 2 EXP 32-1-val(ctr:int32)<(n-(64-val c)+63) DIV 64 ==>
    ~(val(word n:int64) <= val(word_sub (word 64) (word_zx c):int64)) /\
    ~(val(word_ushr (word_add (word_sub (word n) (word_sub (word 64) (word_zx c))) (word 63):int64) 6)
       <= val(word_zx(word_not ctr):int64))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n <= 64-val(c:byte))` ASSUME_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `n-(64-val(c:byte))=0` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    UNDISCH_TAC `2 EXP 32-1-val(ctr:int32)<(n-(64-val(c:byte))+63) DIV 64` THEN ASM_REWRITE_TAC[ADD_CLAUSES;ARITH_RULE `63 DIV 64=0`;LT];ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (word 64) (word_zx (c:byte)):int64=word(64-val c)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[word_zx;WORD_SUB;ARITH_RULE `c<64 ==> c<=64`];ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int64)=n /\ val(word(64-val(c:byte)):int64)=64-val c` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `word_sub (word n) (word(64-val(c:byte))):int64=word(n-(64-val c))` SUBST1_TAC THENL
    [ASM_SIMP_TAC[WORD_SUB;ARITH_RULE `~(n<=a) ==> a<=n`];ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_USHR;GSYM WORD_ADD;VAL_WORD;DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n<2 EXP 63 ==> n-a+63<2 EXP 64`;VAL_WORD_ZX;DIMINDEX_32;DIMINDEX_64;ARITH;VAL_WORD_NOT] THEN ASM_ARITH_TAC);;

let CANDIDATE_CHACHA20_STREAM_CACHED_EXHAUSTED = prove
 (`!pc sp core dst n c ctr lr.
   aligned 16 sp /\ 0 < val(c:byte) /\ val c < 64 /\
   n<2 EXP 63 /\ 2 EXP 32-1-val(ctr:int32)<(n-(64-val c)+63) DIV 64 /\
   nonoverlapping (sp,96) (core,129) /\ nonoverlapping (sp,96) (word pc,908)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) stream_tail_apply_mc /\ read PC s = word pc /\
         read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word n /\ read X30 s=lr /\
         read (memory :> bytes32(word_add core (word 48))) s=ctr /\ read (memory :> bytes8(word_add core (word 128))) s=c)
    (\s. read PC s=word(pc+136) /\ read SP s=sp /\ read X19 s=core /\ read X20 s=dst /\
         read X21 s=word n /\ read (memory :> bytes64(word_add sp (word 40))) s=lr)
    (MAYCHANGE [PC;SP;X8;X9;X10;X19;X20;X21;X29] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,96)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`n:num`;`c:byte`;`ctr:int32`] CHACHA20_CACHE_EXHAUSTED_BUDGET) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(word_zx(c:byte):int32 = word 0)` ASSUME_TAC THENL
    [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0] THEN ASM_SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASSUME_TAC (prove(`word_zx(word_zx(c:byte):int32):int64 = word_zx c`,CONV_TAC WORD_BLAST)) THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC STREAM_TAIL_APPLY_EXEC (1--13) THEN
  SUBGOAL_THEN `read PC s13 = word(pc+52)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD_ZX_GEN;DIMINDEX_64;DIMINDEX_32;MOD_LT;
      ARITH_RULE `n<64 ==> n<2 EXP 64`;ARITH_RULE `n<64 ==> n<2 EXP 32`;ARITH_RULE `0<n ==> ~(n=0)`];ALL_TAC] THEN
  ARM_STEPS_TAC STREAM_TAIL_APPLY_EXEC (14--17) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[prove(`!x y:int64. ~(val y <= val x /\ ~(val(word_sub x y)=0)) <=> val x <= val y`,
    REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_EQ_0;GSYM VAL_EQ] THEN ARITH_TAC);
    prove(`!x:int32. word_zx(word_zx x:int64):int32=x`,GEN_TAC THEN CONV_TAC WORD_BLAST)]) THEN
  SUBGOAL_THEN `read PC s17=word(pc+68)` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ARM_STEPS_TAC STREAM_TAIL_APPLY_EXEC (18--20) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
