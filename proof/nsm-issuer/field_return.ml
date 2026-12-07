(* After the final Vec writer has appended the public_key null, return first
   from serialize_field_inner, then from Request::serialize to the driver and its real binding deallocation call.
   The two live stack frames occupy the first 336 bytes starting at ms. *)
let CANDIDATE_NSM_FINAL_FIELD_TO_BINDING_DROP = prove
 (`!pc dp ms buf orig source fd binding.
    (pc = 0xb33870 /\ dp = 0xb13ed0) /\ aligned 16 ms /\ val ms + 504 < 2 EXP 64 /\ LENGTH binding = 32 /\
    ALLPAIRS nonoverlapping [(ms,504)] [(word pc,632);(word(pc+632),1296);(word dp,960);(buf,77);(orig,16);(source,32)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) nsm_field_mc /\
         aligned_bytes_loaded s (word(pc+632)) nsm_serialize_mc /\
         aligned_bytes_loaded s (word dp) nsm_driver_mc /\ read PC s = word(pc+428) /\
         read SP s = ms /\ read X29 s = word_add ms (word 96) /\
         read X19 s = word_add ms (word 256) /\ read X20 s = word_add ms (word 208) /\
         read (memory :> bytes64(word_add ms (word 64))) s = word_not(word 0) /\
         read (memory :> bytes64(word_add ms (word 96))) s = word_add ms (word 288) /\
         read (memory :> bytes64(word_add ms (word 104))) s = word((pc+632)+928) /\
         read (memory :> bytes64(word_add ms (word 120))) s = word_zx(fd:int32) /\
         read (memory :> bytes64(word_add ms (word 152))) s = word_add ms (word 496) /\
         read (memory :> bytes32(word_add ms (word 216))) s = word 2 /\
         read (memory :> bytes64(word_add ms (word 288))) s = word_add ms (word 576) /\
         read (memory :> bytes64(word_add ms (word 296))) s = word(dp+88) /\
         read (memory :> bytes64(word_add ms (word 304))) s = orig /\
         read (memory :> bytes64(word_add ms (word 432))) s = word 128 /\
         read (memory :> bytes64(word_add ms (word 440))) s = buf /\
         read (memory :> bytes64(word_add ms (word 448))) s = word 77 /\
         read (memory :> bytelist(source,32)) s = binding /\
         read (memory :> bytelist(buf,77)) s = nsm_request_wire binding /\
         read (memory :> bytes64 orig) s = word 32 /\ read (memory :> bytes64(word_add orig (word 8))) s = source)
    (\s. read PC s = word 0xb0f1d8 /\ read X30 s = word(dp+168) /\
         read X0 s = source /\ read X1 s = word 32 /\ read X2 s = word 1 /\
         read X19 s = word 128 /\ read X20 s = buf /\ read X24 s = word 77 /\ read SP s = word_add ms (word 336) /\
         read X29 s = word_add ms (word 576) /\ read X22 s = orig /\ read X23 s = word_zx fd /\
         read (memory :> bytes32(word_add ms (word 216))) s = word 3 /\
         read (memory :> bytes64(word_add ms (word 256))) s = word_not(word 0) /\
         read (memory :> bytes64(word_add ms (word 496))) s = word_not(word 0) /\
         read (memory :> bytes64(word_add ms (word 432))) s = word 128 /\
         read (memory :> bytes64(word_add ms (word 440))) s = buf /\
         read (memory :> bytes64(word_add ms (word 448))) s = word 77 /\
         read (memory :> bytelist(source,32)) s = binding /\
         read (memory :> bytelist(buf,77)) s = nsm_request_wire binding)
    (MAYCHANGE [PC;SP;X0;X1;X2;X8;X9;X19;X20;X21;X22;X23;X24;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add ms (word 216),4);
        memory :> bytes(word_add ms (word 256),8);memory :> bytes(word_add ms (word 496),8)])`,
  let si = nsm_writer_code_image `nsm_serialize_mc:byte list` NSM_SERIALIZE_EXEC
  and di = nsm_writer_code_image `nsm_driver_mc:byte list` NSM_DRIVER_EXEC in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;si;di;SOME_FLAGS] THEN
  DISCH_THEN(fun h -> STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NSM_FIELD_EXEC (1--16) THEN
    ABBREV_TAC `ser = pc + 632` THEN
    SUBGOAL_THEN `aligned_bytes_loaded s16 (word ser) nsm_serialize_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[si]; ALL_TAC] THEN ARM_STEPS_TAC NSM_SERIALIZE_EXEC (17--26) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s26 (word dp) nsm_driver_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[di];ALL_TAC] THEN ARM_STEPS_TAC NSM_DRIVER_EXEC (27--46) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJUNCT1 h] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)));;
