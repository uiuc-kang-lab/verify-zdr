(* On an empty payload and fresh stream cursor, the cipher wrapper constructs
   a zero-block descriptor, calls the linked empty bulk backend, and returns.
   The cursor stays zero and the payload pointer is never dereferenced. *)
let aead_stream_apply_mc = define_word_list "aead_stream_apply_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_AEAD_STREAM_APPLY_BIN")));;
let AEAD_STREAM_START_EXEC =
  let size,steps = cipher_caller_exec aead_stream_apply_mc "aead_stream_start_mc" 0 52 in
  size,Array.map (Option.map (REWRITE_RULE[ADD_CLAUSES])) steps;;
let AEAD_STREAM_LIMIT_EXEC = cipher_caller_exec aead_stream_apply_mc "aead_stream_limit_mc" 124 12;;
let AEAD_STREAM_EMPTY_CALL_EXEC = cipher_caller_exec aead_stream_apply_mc "aead_stream_empty_call_mc" 392 32;;
let AEAD_STREAM_RETURN_EXEC = cipher_caller_exec aead_stream_apply_mc "aead_stream_return_mc" 880 28;;
let AEAD_STREAM_BULK_IMAGE = AEAD_FINAL_CODE_IMAGE `candidate_chacha_apply_mc:byte list` CANDIDATE_CHACHA_BULK_OUTPUT_EXEC;;

let CANDIDATE_AEAD_STREAM_APPLY_EMPTY =
  let native = prove
 (`!pc sp core dst lr.
    pc = 0xb44cd4 /\ aligned 16 sp /\ ALLPAIRS nonoverlapping
      [(sp,96);(word_sub sp (word 176),176);(word_add core (word 128),1)]
      [(word pc,908);(word 0xb44358,872)] /\
    ALLPAIRS nonoverlapping [(sp,96);(word_sub sp (word 176),176)] [(core,129)]
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s = word pc /\
            aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\
            read SP s = word_add sp (word 96) /\ read X0 s = core /\ read X1 s = dst /\
            read X2 s = word 0 /\ read X30 s = lr /\ read (memory :> bytes8(word_add core (word 128))) s = word 0)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 96) /\
            read (memory :> bytes8(word_add core (word 128))) s = word 0)
       (MAYCHANGE [PC;X0;X1;X8;X9] ,, MAYCHANGE SOME_FLAGS ,,
        MAYCHANGE [memory :> bytes(sp,96);memory :> bytes(word_sub sp (word 176),176);
                   memory :> bytes(word_add core (word 128),1)] ,, MAYCHANGE [events])`,
  let sim th steps = ARM_STEPS_TAC th steps in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;SOME_FLAGS;AEAD_STREAM_BULK_IMAGE] THEN STRIP_TAC THEN
  UNDISCH_TAC `pc = 0xb44cd4` THEN DISCH_THEN(fun address ->
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("saved_" ^ fst(dest_const c)) c) [`X19`;`X20`;`X21`;`X22`;`X23`;`X29`] THEN
  ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `counter = read (memory :> bytes32(word_add core (word 48))) s0` THEN
  sim AEAD_STREAM_START_EXEC (1--13) THEN sim AEAD_STREAM_LIMIT_EXEC (14--16) THEN RULE_ASSUM_TAC(REWRITE_RULE[LE_0]) THEN
  sim AEAD_STREAM_EMPTY_CALL_EXEC (17--23) THEN
  SUBGOAL_THEN `word(pc+18446744073709549188):int64 = word 0xb44358` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[address] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV);ALL_TAC] THEN
  MP_TAC(SPECL [`0xb44358`;`word_sub sp (word 176):int64`;`word_add sp (word 8):int64`;
                 `word(pc+420):int64`] CANDIDATE_CHACHA20_BULK_EMPTY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
  REWRITE_TAC[AEAD_STREAM_BULK_IMAGE;WORD_RULE `word_add (word_sub sp (word 176)) (word 176):int64 = sp`;
    WORD_RULE `word_add (word_add sp (word 8)) (word 16):int64 = word_add sp (word 24)`] THEN
  ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s24" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  sim AEAD_STREAM_EMPTY_CALL_EXEC [25] THEN sim AEAD_STREAM_RETURN_EXEC (26--32) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[])) in
  REWRITE_RULE[] (SPEC `0xb44cd4` native);;
