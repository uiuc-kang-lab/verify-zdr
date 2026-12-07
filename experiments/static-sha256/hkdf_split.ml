(* Noise Split inlines its three-call, empty-input HKDF. The HMAC entry
   lies 284 bytes before the start of this linked symbol. *)
let candidate_split_mc = define_word_list "candidate_split_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_SPLIT_BIN")));;
let CANDIDATE_SPLIT_EXEC = ARM_MK_EXEC_RULE candidate_split_mc;;

let SPLIT_HMAC_BACK_BRANCH = prove
 (`!pc. word(pc+18446744073709551332):int64 = word_sub (word pc) (word 284)`,
  GEN_TAC THEN REWRITE_TAC[WORD_ADD;GSYM (WORD_REDUCE_CONV `word_neg(word 284:int64)`)] THEN CONV_TAC WORD_RULE);;

let CANDIDATE_SPLIT_EXTRACT_CALL = prove
 (`!pc sp result receiver ck k role.
    aligned 16 sp /\ nonoverlapping (sp,272) (word pc,600) /\ nonoverlapping (sp,272) (ck,32)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_split_mc /\
           read PC s = word pc /\ read SP s = word_add sp (word 272) /\
           C_ARGUMENTS [result;receiver;ck;role] s /\ read (memory :> bytes256 ck) s = k)
      (\s. read PC s = word_sub (word pc) (word 284) /\ read SP s = sp /\ read X30 s = word(pc+72) /\
           read X29 s = word_add sp (word 192) /\ read X22 s = receiver /\ read X23 s = sp /\ read X25 s = word 1 /\
           C_ARGUMENTS [word_add sp (word 76);receiver;ck;word 1;word 0] s /\
           read (memory :> bytes256 ck) s = k /\ read (memory :> bytes(word 1,0)) s = num_of_bytelist [])
      (MAYCHANGE [PC;SP;X0;X3;X4;X19;X20;X21;X22;X23;X24;X25;X29;X30] ,,
       MAYCHANGE [memory :> bytes(sp,272)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS;num_of_bytelist] THEN
  SUBGOAL_THEN `!s:armstate. read (memory :> bytes(word 1,0)) s = 0` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE;bytes]; ALL_TAC] THEN
  ARM_SIM_TAC CANDIDATE_SPLIT_EXEC (1--18) THEN REWRITE_TAC[SPLIT_HMAC_BACK_BRANCH] THEN CONV_TAC WORD_RULE);;

let CANDIDATE_SPLIT_EXPAND1_CALL = prove
 (`!pc sp receiver prk.
    nonoverlapping (sp,272) (word pc,600)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_split_mc /\ read PC s = word(pc+72) /\ read SP s = sp /\
           read X29 s = word_add sp (word 192) /\ read X22 s = receiver /\ read X25 s = word 1 /\
           read (memory :> bytes256(word_add sp (word 76))) s = prk)
      (\s. read PC s = word_sub (word pc) (word 284) /\ read X30 s = word(pc+100) /\ read SP s = sp /\
           C_ARGUMENTS [word_add sp (word 112);receiver;word_add sp (word 76);word_add sp (word 108);word 1] s /\
           read (memory :> bytes256(word_add sp (word 76))) s = prk /\
           read (memory :> bytes8(word_add sp (word 108))) s = word 1)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X30] ,,
       MAYCHANGE [memory :> bytes8(word_add sp (word 108))] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ARM_SIM_TAC CANDIDATE_SPLIT_EXEC (1--7) THEN REWRITE_TAC[SPLIT_HMAC_BACK_BRANCH] THEN CONV_TAC WORD_RULE);;

let CANDIDATE_SPLIT_EXPAND2_CALL = prove
 (`!pc sp receiver prk first.
    nonoverlapping (sp,272) (word pc,600)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_split_mc /\ read PC s = word(pc+100) /\ read SP s = sp /\
           read X29 s = word_add sp (word 192) /\ read X22 s = receiver /\ read X23 s = sp /\
           read (memory :> bytes256(word_add sp (word 76))) s = prk /\
           read (memory :> bytes256(word_add sp (word 112))) s = first)
      (\s. read PC s = word_sub (word pc) (word 284) /\ read X30 s = word(pc+140) /\ read SP s = sp /\
           C_ARGUMENTS [word_add sp (word 32);receiver;word_add sp (word 76);word_add sp (word 144);word 33] s /\
           read (memory :> bytes256(word_add sp (word 76))) s = prk /\
           read (memory :> bytes(word_add sp (word 144),33)) s = val first + 2 EXP 256 * 2)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [Q0;Q1] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 144),33)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;CANDIDATE_HKDF_EXPAND2_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN MEMORY_SPLIT_TAC 0 THEN ARM_STEPS_TAC CANDIDATE_SPLIT_EXEC (1--10) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;WORD_ADD_ASSOC_CONSTS;
      VAL_WORD;DIMINDEX_8;ARITH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[SPLIT_HMAC_BACK_BRANCH;EQ_ADD_RCANCEL;VAL_EQ] THEN REPEAT CONJ_TAC THEN (CONV_TAC WORD_RULE ORELSE CONV_TAC WORD_BLAST));;

(* Once HMAC has returned and the 33-byte expansion input has been cleared,
   the linked role switch chooses the send/receive order and clears the PRK. *)
let CANDIDATE_SPLIT_ORDERED_KEYS = prove
 (`!pc sp out (initiator:bool) (first:int256) (second:int256).
    aligned 16 sp /\ nonoverlapping (sp,272) (word pc,600) /\
    nonoverlapping (out,64) (word pc,600) /\ nonoverlapping (out,64) (sp,272)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_split_mc /\ read PC s = word(pc+152) /\
           read SP s = sp /\ read X29 s = word_add sp (word 192) /\ read X20 s = out /\
           read X21 s = word(bitval initiator) /\ read X23 s = sp /\ read X24 s = word_add sp (word 32) /\
           read (memory :> bytes256(word_add sp (word 112))) s = first /\
           read (memory :> bytes256(word_add sp (word 32))) s = second)
      (\s. read PC s = word(pc+316) /\ read SP s = sp /\
           read (memory :> bytes256 out) s = (if initiator then first else second) /\
           read (memory :> bytes256(word_add out (word 32))) s = (if initiator then second else first) /\
           read (memory :> bytes256(word_add sp (word 76))) s = word 0)
      (MAYCHANGE [PC;X8;X9] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(sp,32);memory :> bytes(word_add sp (word 76),32);
                  memory :> bytes(out,64)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BOOL_CASES_TAC `initiator:bool` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES;SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN MEMORY_SPLIT_TAC 0 THEN
  ARM_STEPS_TAC CANDIDATE_SPLIT_EXEC (1--41) THEN ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC (ONCE_DEPTH_CONV (fun tm ->
      if tm = `read (memory :> bytes256(word_add sp (word 76))) s41`
      then READ_MEMORY_MERGE_CONV 5 tm else failwith "prk")) THEN
  ASM_REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* Final 64 byte stores retire the old chaining key and transcript hash. *)
let CANDIDATE_SPLIT_RETIRE_STATE = prove
 (`!pc sp ctx lr.
    aligned 16 sp /\ nonoverlapping (ctx,64) (word pc,600) /\ nonoverlapping (ctx,64) (sp,272)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_split_mc /\ read PC s = word(pc+316) /\
           read SP s = sp /\ read X19 s = ctx /\ read (memory :> bytes64(word_add sp (word 200))) s = lr)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 272) /\ read (memory :> bytes512 ctx) s = word 0)
      (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X24;X25;X28;X29;X30] ,,
       MAYCHANGE [memory :> bytes(ctx,64)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CANDIDATE_SPLIT_EXEC (1--71) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC (ONCE_DEPTH_CONV READ_MEMORY_FULLMERGE_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;
