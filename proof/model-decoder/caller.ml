(* The successful Workspace path inside LinuxPlatform::session sets the actual
   model/cache slice arguments and indirect result pointer for the constructor. *)
needs "arm/proofs/base.ml";;
let bf16_session_call_mc = define_word_list "bf16_session_call_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_DECODER_CALL_BIN")));;
let BF16_SESSION_EXEC = ARM_MK_EXEC_RULE bf16_session_call_mc;;

let CANDIDATE_BF16_SERVICE_CALL = prove
 (`!pc sp state workspace model nbytes cache cells.
    aligned 16 sp /\
    ALLPAIRS nonoverlapping [(word_add state (word 72),168);(sp,64)]
      [(word pc,128);(workspace,168)] /\
    nonoverlapping (sp,64) (state,240)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) bf16_session_call_mc /\ read PC s=word pc /\
           read SP s=sp /\ read X24 s=state /\ read X26 s=workspace /\
           read (memory :> bytes64(word_add state (word 8))) s=model /\
           read (memory :> bytes64(word_add state (word 16))) s=nbytes /\
           read (memory :> bytes64(word_add workspace (word 8))) s=cache /\
           read (memory :> bytes64(word_add workspace (word 16))) s=cells)
      (\s. read PC s=word(pc+199068) /\ read X30 s=word(pc+128) /\ read SP s=sp /\
           read X0 s=model /\ read X1 s=nbytes /\ read X2 s=cache /\ read X3 s=cells /\
           read X4 s=word 2048 /\ read X8 s=word_add sp (word 136256))
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X9;X22;X23;X27;X28;X30] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add state (word 72),168);memory :> bytes(sp,64)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
   ARM_SIM_TAC BF16_SESSION_EXEC (1--32) THEN
   REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC WORD_REDUCE_CONV);;
