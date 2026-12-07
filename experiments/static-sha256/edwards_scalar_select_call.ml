(* Initialize the Edwards accumulator (0:1:1:0) and dispatch the most
   significant recoded digit to the linked signed table selector. *)
let edwards_scalar_identity = new_definition
 `edwards_scalar_identity = ((\i:num. 0),(\i:num. if i=0 then 1 else 0),
                            (\i:num. if i=0 then 1 else 0),(\i:num. 0))`;;
let CANDIDATE_EDWARDS_SCALAR_FIRST_SELECT_CALL = prove
 (`!pc sp (digit:byte).
   pc=0xb47268 /\ aligned 16 (sp:int64) /\ nonoverlapping(sp,2016)(word pc,1556) ==>
   ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+740) /\
         read SP s=sp /\ read X29 s=word_add sp (word 1952) /\ read X21 s=word_add sp (word 1472) /\
         read(memory :> bytes8(word_add sp (word 1343))) s=digit /\
         read(memory :> bytes128(word 0xad4fc0)) s=word 1 /\ read(memory :> bytes128(word 0xad4fd0)) s=word 0)
    (\s. read PC s=word 0xb4653c /\ read X30 s=word(pc+824) /\ read SP s=sp /\
         read X0 s=word_add sp (word 1792) /\ read X1 s=sp /\ read X2 s=word_zx digit /\
         read X21 s=word_add sp (word 1792) /\ edwards_completed_at (word_add sp (word 1472)) edwards_scalar_identity s)
    (MAYCHANGE[PC;X0;X1;X2;X8;X21;X30] ,, MAYCHANGE[Q0;Q1;Q2] ,,
      MAYCHANGE[memory :> bytes(word_add sp (word 1472),160)] ,, MAYCHANGE[events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun g->let loc,r=CONJ_PAIR g in STRIP_ASSUME_TAC r THEN
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--3) THEN
   RULE_ASSUM_TAC(fun h->if is_eq(concl h) && lhs(concl h)=`read X8 s3` then
     CONV_RULE(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV))(REWRITE_RULE[loc;GSYM WORD_ADD;GSYM WORD_SUB]h) else h) THEN
   ARM_STEPS_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (4--21) THEN ENSURES_FINAL_STATE_TAC THEN
   REWRITE_TAC[edwards_scalar_identity;edwards_completed_at;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
   let zero=prove(`word 0:int128=word_join(word 0:int64)(word 0:int64)`,CONV_TAC WORD_BLAST) and
       one=prove(`word 1:int128=word_join(word 0:int64)(word 1:int64)`,CONV_TAC WORD_BLAST) in
   EVERY_ASSUM(fun h->try let joined=CONV_RULE(RAND_CONV(REWR_CONV zero ORELSEC REWR_CONV one))h in
     STRIP_ASSUME_TAC(REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;ARITH](MATCH_MP EDWARDS_VECTOR_HALVES joined)) with Failure _->ALL_TAC) THEN
   ASM_REWRITE_TAC[loc;GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
   CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_BLAST)));;
