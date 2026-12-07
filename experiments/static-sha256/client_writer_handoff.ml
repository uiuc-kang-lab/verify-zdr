(* The HKDF return carries the second 32-byte output at SP+176. The writer
   copies it for the sealing adapter and supplies an empty plaintext slice. *)
let CLIENT_NOISE_WRITER_SEAL_CALL = prove
 (`!pc sp receiver key. aligned 16 sp /\ nonoverlapping(sp,224)(word pc,784)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+220) /\
            read SP s=sp /\ read X29 s=word_add sp(word 304) /\ read X21 s=receiver /\
            read(memory :> bytes256(word_add sp(word 176))) s=key)
       (\s. read PC s=word(pc+1634084) /\ read X30 s=word(pc+276) /\
            C_ARGUMENTS [receiver;word_add sp(word 112);word 0;word_add sp(word 48);word 32;
                         word_add sp(word 303);word 0;word_add sp(word 208)] s /\
            read(memory :> bytes64 sp) s=word 16 /\ read(memory :> bytes128(word_add sp(word 208))) s=word 0 /\
            read(memory :> bytes256(word_add sp(word 112))) s=key)
       (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(sp,8);memory :> bytes(word_add sp(word 112),32);
                   memory :> bytes(word_add sp(word 208),16)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   client_writer_split256 `key:int256` THEN ARM_STEPS_TAC CLIENT_NOISE_WRITER_EXEC (1--14) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
   ((CONV_TAC WORD_RULE THEN NO_TAC) ORELSE
    (CONV_TAC(READ_MEMORY_SPLIT_CONV 1) THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[])));;
