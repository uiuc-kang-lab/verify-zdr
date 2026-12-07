(* Start at the adapter return with its tagged Snow result. Keep the concrete
   caller image, chaining key and argument registers needed by HKDF, while
   proving both outcomes of the native all-zero test. *)

let CANDIDATE_WRITER_DH_TO_HKDF = prove
 (`!pc sp ck receiver k lo hi. pc=0xb06eb8 /\ aligned 16 sp /\
   nonoverlapping (word_add sp (word 64),32) (word pc,1364) /\
   nonoverlapping (word_add sp (word 64),32) (ck,32) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s=word(pc+112) /\
         read SP s=sp /\ read X29 s=word_add sp (word 304) /\ read X21 s=receiver /\ read X19 s=ck /\
         read (memory :> bytes256 ck) s=k /\ read (memory :> bytes8(word_add sp (word 160))) s=word 1 /\
         read (memory :> bytes128(word_add sp (word 161))) s=lo /\
         read (memory :> bytes128(word_add sp (word 177))) s=hi /\
         read (memory :> bytes128(word 0x2006f0)) s=noise_dh_mask)
    (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\
         read PC s=(if lo=word 0 /\ hi=word 0 then word(pc+1036) else word(pc+204)) /\
         read SP s=sp /\ read X29 s=word_add sp (word 304) /\ read X21 s=receiver /\ read X19 s=ck /\
         read (memory :> bytes256 ck) s=k /\
         read (memory :> bytes256(word_add sp (word 64))) s=word_join hi lo)
    (MAYCHANGE [PC;X8;X9] ,, MAYCHANGE [Q0;Q1;Q2;Q3;Q4] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 64),32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun guard -> let phys,geom=CONJ_PAIR guard in
   MP_TAC geom THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
   ARM_STEPS_TAC NOISE_WRITER_DH_CALLER_EXEC (1--6) THEN
   SUBGOAL_THEN `read X8 s6 = word 0x200000` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[] THEN REWRITE_TAC[phys] THEN CONV_TAC(DEPTH_CONV (NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV));
     DISCARD_ASSUMPTIONS_TAC (fun th -> let c=concl th in is_eq c && lhs c = `read X8 s6` && vfree_in `pc:num` c) THEN
     ARM_STEPS_TAC NOISE_WRITER_DH_CALLER_EXEC [7] THEN ARM_STEPS_TAC NOISE_DH_WRITER_GATE_EXEC (8--23) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
      [NOISE_DH_GATE_BRANCH_TAC;
       ASM_REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;WORD_ADD_ASSOC_CONSTS] THEN
       CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]]]));;

let CANDIDATE_READER_DH_TO_HKDF = prove
 (`!pc sp ck receiver k lo hi. pc=0xb06660 /\ aligned 16 sp /\
   nonoverlapping (word_add sp (word 192),32) (word pc,2136) /\
   nonoverlapping (word_add sp (word 192),32) (ck,32) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s=word(pc+116) /\
         read SP s=sp /\ read X29 s=word_add sp (word 560) /\ read X22 s=receiver /\ read X20 s=ck /\
         read (memory :> bytes256 ck) s=k /\ read (memory :> bytes8(word_add sp (word 352))) s=word 1 /\
         read (memory :> bytes128(word_add sp (word 353))) s=lo /\
         read (memory :> bytes128(word_add sp (word 369))) s=hi /\
         read (memory :> bytes128(word 0x2006f0)) s=noise_dh_mask)
    (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\
         read PC s=(if lo=word 0 /\ hi=word 0 then word(pc+1148) else word(pc+208)) /\
         read SP s=sp /\ read X29 s=word_add sp (word 560) /\ read X22 s=receiver /\ read X20 s=ck /\
         read (memory :> bytes256 ck) s=k /\
         read (memory :> bytes256(word_add sp (word 192))) s=word_join hi lo)
    (MAYCHANGE [PC;X8;X9] ,, MAYCHANGE [Q0;Q1;Q2;Q3;Q4] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 192),32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun guard -> let phys,geom=CONJ_PAIR guard in
   MP_TAC geom THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
   ARM_STEPS_TAC NOISE_READER_DH_CALLER_EXEC (1--6) THEN
   SUBGOAL_THEN `read X8 s6 = word 0x200000` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[] THEN REWRITE_TAC[phys] THEN CONV_TAC(DEPTH_CONV (NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV));
     DISCARD_ASSUMPTIONS_TAC (fun th -> let c=concl th in is_eq c && lhs c = `read X8 s6` && vfree_in `pc:num` c) THEN
     ARM_STEPS_TAC NOISE_READER_DH_CALLER_EXEC [7] THEN ARM_STEPS_TAC NOISE_DH_READER_GATE_EXEC (8--23) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
      [NOISE_DH_GATE_BRANCH_TAC;
       ASM_REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;WORD_ADD_ASSOC_CONSTS] THEN
       CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]]]));;
