(* The client checks the Option discriminant before reducing both 128-bit
   halves of the returned X25519 contribution with its linked SIMD mask. *)
let CLIENT_NOISE_WRITER_NONE = prove
 (`!pc sp. ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+104) /\
         read X29 s=word_add sp(word 304) /\ read(memory :> bytes8(word_add sp(word 224))) s=word 0)
    (\s. read PC s=word(pc+492)) (MAYCHANGE [PC;X8] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC CLIENT_NOISE_WRITER_EXEC (1--2));;

let CLIENT_NOISE_WRITER_SOME = prove
 (`!pc sp. ensures arm
   (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+104) /\
        read X29 s=word_add sp(word 304) /\ read(memory :> bytes8(word_add sp(word 224))) s=word 1)
   (\s. read PC s=word(pc+112)) (MAYCHANGE [PC;X8] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC CLIENT_NOISE_WRITER_EXEC (1--2));;

let CLIENT_NOISE_WRITER_LOAD_SHARED = prove
 (`!pc sp lo hi. pc=0x3849a4 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+112) /\
         read X29 s=word_add sp(word 304) /\ read(memory :> bytes128(word_add sp(word 225))) s=lo /\
         read(memory :> bytes128(word_add sp(word 241))) s=hi /\ read(memory :> bytes128(word 0x201920)) s=noise_dh_mask)
    (\s. read PC s=word(pc+132) /\ read Q0 s=lo /\ read Q1 s=hi /\ read Q4 s=noise_dh_mask)
    (MAYCHANGE [PC;X8] ,, MAYCHANGE [Q0;Q1;Q4] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun phys->ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CLIENT_NOISE_WRITER_EXEC (1--4) THEN
   SUBGOAL_THEN `read X8 s4=word 0x201000` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[] THEN REWRITE_TAC[phys] THEN CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV));
     DISCARD_ASSUMPTIONS_TAC(fun th->let c=concl th in is_eq c && lhs c=`read X8 s4` && vfree_in `pc:num` c) THEN
     ARM_STEPS_TAC CLIENT_NOISE_WRITER_EXEC [5] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]));;

let CLIENT_NOISE_WRITER_ZERO_CHECK = prove
 (`!pc sp lo hi. aligned 16 sp /\ nonoverlapping(word_add sp(word 80),32)(word pc,784)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+132) /\
          read SP s=sp /\ read Q0 s=lo /\ read Q1 s=hi /\ read Q4 s=noise_dh_mask)
     (\s. read PC s=(if lo=word 0 /\ hi=word 0 then word(pc+500) else word(pc+196)) /\
          read(memory :> bytes128(word_add sp(word 80))) s=lo /\ read(memory :> bytes128(word_add sp(word 96))) s=hi)
     (MAYCHANGE [PC;X8;X9] ,, MAYCHANGE [Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(word_add sp(word 80),32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ARM_SIM_TAC CLIENT_NOISE_WRITER_EXEC (1--16) THEN
  NOISE_DH_GATE_BRANCH_TAC);;

let CLIENT_NOISE_WRITER_ABSENT_RETURN = prove
 (`!pc sp lr. aligned 16 sp /\ nonoverlapping(sp,368)(word pc,784)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+492) /\ read SP s=sp /\
           read(memory :> bytes64(word_add sp(word 312))) s=lr)
      (\s. read PC s=lr /\ read X30 s=lr /\ read X0 s=word 0 /\ read SP s=word_add sp(word 368) /\
           read(memory :> bytes256(word_add sp(word 48))) s=word 0)
      (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X28;X29;X30] ,,
       MAYCHANGE [memory :> bytes(word_add sp(word 48),32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CLIENT_NOISE_WRITER_EXEC (1--40) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(READ_MEMORY_SPLIT_CONV 5) THEN
  CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let CLIENT_NOISE_WRITER_ZERO_RETURN = prove
 (`!pc sp lr. aligned 16 sp /\ nonoverlapping(sp,368)(word pc,784)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+500) /\ read SP s=sp /\
           read(memory :> bytes64(word_add sp(word 312))) s=lr)
      (\s. read PC s=lr /\ read X30 s=lr /\ read X0 s=word 0 /\ read SP s=word_add sp(word 368) /\
           read(memory :> bytes512(word_add sp(word 48))) s=word 0)
      (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X28;X29;X30] ,,
       MAYCHANGE [memory :> bytes(word_add sp(word 48),64)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CLIENT_NOISE_WRITER_EXEC (1--71) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(READ_MEMORY_SPLIT_CONV 6) THEN
  CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;
