(* At the end of each lower window, the accumulator is the result of the
   linked group addition. Exactly the zero counter exits to conversion. *)
let CANDIDATE_EDWARDS_SCALAR_DIGIT_BRANCH = prove
 (`!pc k. k<63 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\
         read PC s=word(pc+1456) /\ read X22 s=word k)
    (\s. read PC s=word(pc+(if k=0 then 1468 else 852)) /\
         read X22 s=word_sub(word k)(word 1))
    (MAYCHANGE[PC;X22] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE[events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--3) THEN ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN `val(word k:int64)=k` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `(word_add (word_sub (word k) (word 1)) (word 1):int64=word 0 <=> k=0)` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_RULE `word_add (word_sub a b) b:int64=a`;GSYM VAL_EQ;VAL_WORD;VAL_WORD_0;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k<63 ==> k<2 EXP 64`];ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH;GSYM WORD_ADD;GSYM WORD_SUB] THEN
  ASM_CASES_TAC `k=0` THEN ASM_REWRITE_TAC[VAL_WORD_0;WORD_RULE `word_add (word_sub a b) b:int64=a`] THEN TRY(CONV_TAC WORD_RULE));;
let edwards_scalar_add_dispatch start length =
 let i=mk_small_numeral start and j=mk_small_numeral(start+4*length) in
 GEN_ALL(prove(vsubst[i,`i:num`;j,`j:num`]
  `pc=0xb47268 ==>
   ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+i) /\
         read SP s=sp /\ read X29 s=word_add sp (word 1952))
    (\s. read PC s=word 0xb46ff4 /\ read X30 s=word(pc+j) /\ read SP s=sp /\
         read X8 s=word_add sp (word 1632) /\ read X0 s=word_add sp (word 1472) /\ read X1 s=word_add sp (word 1792))
    (MAYCHANGE[PC;X0;X1;X8;X20;X30] ,, MAYCHANGE[events])`,
  DISCH_THEN(fun loc->ARM_SIM_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--length) THEN
  REWRITE_TAC[loc;GSYM WORD_ADD;GSYM WORD_SUB] THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN TRY(CONV_TAC WORD_RULE))));;
let CANDIDATE_EDWARDS_SCALAR_FIRST_ADD_DISPATCH = edwards_scalar_add_dispatch 824 5;;
let CANDIDATE_EDWARDS_SCALAR_DIGIT_ADD_DISPATCH = edwards_scalar_add_dispatch 1440 4;;
