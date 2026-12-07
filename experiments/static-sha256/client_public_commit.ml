(* This adapter publishes the public key before calling Snow again to retire
   the private key. The caller-owned output is outside the 80-byte frame. *)
let CLIENT_PUBLIC_COMMIT_RESET = prove
 (`!pc sp obj out point. pc=0x5139b8 /\ aligned 16 sp /\ nonoverlapping(out,32)(word pc,304)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_public_adapter_mc /\ read PC s=word(pc+104) /\ read SP s=sp /\
         read X0 s=word_add obj(word 32) /\ read X1 s=word 32 /\ read X19 s=out /\ read X20 s=obj /\ read X21 s=word 0x514258 /\
         read(memory :> bytes256(word_add obj(word 32))) s=point)
    (\s. read PC s=word 0x514258 /\ read X30 s=word(pc+140) /\ C_ARGUMENTS [obj;word 0x22e340;word 32] s /\
         read(memory :> bytes256 out) s=point)
    (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(out,32)] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN UNDISCH_THEN `pc=0x5139b8` (fun physical -> MEMORY_SPLIT_TAC 0 THEN
   ARM_STEPS_TAC CLIENT_PUBLIC_ADAPTER_EXEC (1--9) THEN ENSURES_FINAL_STATE_TAC THEN
   ASM_REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
   ASM_REWRITE_TAC[physical] THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_BLAST)));;

let CLIENT_PUBLIC_RETURN_SAVED = prove
 (`!pc sp fp lr r19 r20 r21 r22. aligned 16 sp /\ nonoverlapping(sp,80)(word pc,304)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_public_adapter_mc /\ read PC s=word(pc+140) /\ read SP s=sp /\
         read(memory :> bytes64(word_add sp(word 32))) s=fp /\ read(memory :> bytes64(word_add sp(word 40))) s=lr /\
         read(memory :> bytes64(word_add sp(word 48))) s=r22 /\ read(memory :> bytes64(word_add sp(word 56))) s=r21 /\
         read(memory :> bytes64(word_add sp(word 64))) s=r20 /\ read(memory :> bytes64(word_add sp(word 72))) s=r19)
    (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 80) /\ read X29 s=fp /\ read X19 s=r19 /\
         read X20 s=r20 /\ read X21 s=r21 /\ read X22 s=r22 /\ read(memory :> bytes256 sp) s=word 0)
    (MAYCHANGE [PC;SP;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE [memory :> bytes(sp,32)] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CLIENT_PUBLIC_ADAPTER_EXEC (1--37) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(READ_MEMORY_SPLIT_CONV 5) THEN CONV_TAC WORD_REDUCE_CONV THEN
   ASM_REWRITE_TAC[]);;
