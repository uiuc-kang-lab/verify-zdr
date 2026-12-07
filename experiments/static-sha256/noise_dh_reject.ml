(* Complete both concrete zero-contribution error exits. The writer returns
   false and the reader writes the None tag. Both erase the 64-byte region
   holding the contribution and the previous stack temporary. *)

let NOISE_DH_WRITER_REJECT_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "noise_dh_write_reject_mc" 1036 292;;
let CANDIDATE_WRITER_DH_REJECT = prove
 (`!pc sp lr. aligned 16 sp /\ nonoverlapping (sp,400) (word pc,1364)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s=word(pc+1036) /\ read SP s=sp /\
          read (memory :> bytes64(word_add sp (word 312))) s=lr)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 400) /\ read X0 s=word 0 /\
          !i. i<64 ==> read (memory :> bytes8(word_add sp (word (32+i)))) s=word 0)
     (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 32),64)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARM_SIM_TAC NOISE_DH_WRITER_REJECT_EXEC (1--73));;

let NOISE_DH_READER_REJECT_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_dh_read_reject_mc" 1148 8;;
let NOISE_DH_READER_WIPE_EXEC = cipher_caller_exec cipher_read_handshake_mc "noise_dh_read_wipe_mc" 1812 288;;
let CANDIDATE_READER_DH_REJECT = prove
 (`!pc sp lr out. aligned 16 sp /\ nonoverlapping (sp,656) (word pc,2136) /\ nonoverlapping (out,1) (sp,656) /\ nonoverlapping (out,1) (word pc,2136)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s=word(pc+1148) /\ read SP s=sp /\ read X19 s=out /\
          read (memory :> bytes64(word_add sp (word 568))) s=lr)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 656) /\ read (memory :> bytes8 out) s=(word 0:byte) /\
          !i. i<64 ==> read (memory :> bytes8(word_add sp (word (160+i)))) s=word 0)
     (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 160),64);memory :> bytes(out,1)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NOISE_DH_READER_REJECT_EXEC (1--2) THEN
  ARM_STEPS_TAC NOISE_DH_READER_WIPE_EXEC (3--74) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
