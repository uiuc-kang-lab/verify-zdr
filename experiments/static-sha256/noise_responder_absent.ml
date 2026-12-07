(* A consumed primitive option returns None and clears all 32 private bytes. *)
let CANDIDATE_RESPONDER_PRIMITIVES_ABSENT = prove
 (`!pc sp receiver out private lr. aligned 16 sp /\
   ALLPAIRS nonoverlapping [(sp,544);(receiver,64);(out,401);(private,32)] [(word pc,668)] /\
   ALLPAIRS nonoverlapping [(sp,544)] [(receiver,64);(out,401);(private,32)] /\
   nonoverlapping(receiver,64)(out,401) /\ nonoverlapping(receiver,64)(private,32) /\
   nonoverlapping(out,401)(private,32)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_build_responder_mc /\ read PC s=word pc /\
      read SP s=word_add sp(word 544) /\ read X30 s=lr /\ read X0 s=receiver /\ read X1 s=private /\
      read X8 s=out /\ read(memory :> bytes64(word_add receiver(word 8))) s=word 0)
    (\s. read PC s=lr /\ read SP s=word_add sp(word 544) /\
      read(memory :> bytes8(word_add out(word 400))) s=word 2 /\
      read(memory :> bytes256 private) s=word 0 /\ read(memory :> bytes64(word_add receiver(word 8))) s=word 0)
    (MAYCHANGE [PC;SP;X8;X19;X20;X21;X22;X28;X29;X30] ,,
     MAYCHANGE [memory :> bytes(word_add sp(word 480),64);memory :> bytes(word_add receiver(word 8),8);
       memory :> bytes(private,32);memory :> bytes(word_add out(word 400),1)] ,, MAYCHANGE [events])`,
   REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   ARM_SIM_TAC CANDIDATE_BUILD_RESPONDER_EXEC (1--50) THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN
   CONV_TAC(READ_MEMORY_SPLIT_CONV 5) THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN
   CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)));;
