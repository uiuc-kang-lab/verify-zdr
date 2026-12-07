(* Between the fourth doubling and the lower signed selection the machine
   copies ten vectors, loads the current byte at digits[k], and calls select. *)
let edwards_scalar_extended_words = new_definition
 `edwards_scalar_extended_words sp off (pairs:num->int128) s <=>
    !i. i<10 ==> read(memory :> bytes128(word_add sp (word(off+16*i)))) s=pairs i`;;
let CANDIDATE_EDWARDS_SCALAR_LOWER_SELECT_CALL = prove
 (`!pc sp k (digit:byte) pairs.
   pc=0xb47268 /\ k<63 /\ aligned 16 (sp:int64) /\ nonoverlapping(sp,2016)(word pc,1556) ==>
   ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+1364) /\
         read SP s=sp /\ read X29 s=word_add sp (word 1952) /\ read X22 s=word k /\
         read X23 s=word_add sp (word 1280) /\ read(memory :> bytes8(word_add sp (word(1280+k)))) s=digit /\
         edwards_scalar_extended_words sp 1792 pairs s)
    (\s. read PC s=word 0xb4653c /\ read X30 s=word(pc+1440) /\ read SP s=sp /\
         read X0 s=word_add sp (word 1792) /\ read X1 s=sp /\ read X2 s=word_zx digit /\
         edwards_scalar_extended_words sp 1472 pairs s)
    (MAYCHANGE[PC;X0;X1;X2;X30] ,, MAYCHANGE[Q0;Q1;Q2] ,,
     MAYCHANGE[memory :> bytes(word_add sp (word 1472),160)] ,, MAYCHANGE[events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun g->let pc,r=CONJ_PAIR g in STRIP_ASSUME_TAC r THEN
  REWRITE_TAC[edwards_scalar_extended_words] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun h->if is_forall(concl h) then
    MAP_EVERY(fun n->ASSUME_TAC(REWRITE_RULE[ARITH](SPEC(mk_small_numeral n)h)))(0--9) else failwith "pairs") THEN
  SUBGOAL_THEN `word_add(word_add sp (word 1280))(word k):int64=word_add sp (word(1280+k))` ASSUME_TAC THENL
   [CONV_TAC WORD_RULE;ALL_TAC] THEN
  ARM_STEPS_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--19) THEN ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN ASM_REWRITE_TAC[pc;WORD_ADD_ASSOC_CONSTS;ARITH;GSYM WORD_ADD;GSYM WORD_SUB] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN TRY(CONV_TAC WORD_BLAST)));;
