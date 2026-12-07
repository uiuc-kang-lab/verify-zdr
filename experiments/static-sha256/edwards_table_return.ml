let CANDIDATE_EDWARDS_TABLE_COPY_CALL = prove
 (`!pc sp out. pc=0xb46b08 /\ aligned 16 sp ==>
   ensures arm (\s. aligned_bytes_loaded s (word pc) candidate_edwards_table_mc /\ read PC s=word(pc+1212) /\
     read SP s=sp /\ read(memory :> bytes64 sp) s=out)
    (\s. read PC s=word 0xb8d220 /\ read X30 s=word(pc+1228) /\ read X0 s=out /\
     read X1 s=word_add sp (word 16) /\ read X2 s=word 1280)
    (MAYCHANGE[PC;X0;X1;X2;X30] ,, MAYCHANGE[events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun g->let loc,al=CONJ_PAIR g in ASSUME_TAC al THEN
   ARM_SIM_TAC CANDIDATE_EDWARDS_TABLE_EXEC (1--4) THEN
   REWRITE_TAC[loc;GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN TRY(CONV_TAC WORD_RULE)));;
let CANDIDATE_EDWARDS_TABLE_RET =
 let s=`s:armstate` in let pre=mk_abs(s,mk_conj(
   `aligned_bytes_loaded s (word pc) candidate_edwards_table_mc /\ read PC s=word(pc+1228) /\ read SP s=sp`,
   edwards_save_slots edwards_table_slots)) and post=mk_abs(s,mk_conj(
   `read PC s=lr /\ read SP s=word_add sp (word 1888)`,edwards_save_arguments edwards_table_slots)) in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `aligned 16 (sp:int64) ==> ensures arm P Q (MAYCHANGE[PC;SP;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE[events])`,
  DISCH_TAC THEN ARM_SIM_TAC CANDIDATE_EDWARDS_TABLE_EXEC (1--8) THEN REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH]));;
