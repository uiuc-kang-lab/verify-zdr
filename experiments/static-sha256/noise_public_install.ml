(* Clamp both endpoint bytes in the temporary passed to Snow's first setter.
   The six saved words also carry the caller's ABI state through retirement. *)
let CANDIDATE_PUBLIC_INSTALL = prove
 (`!pc sp adapter obj private out raw fp lr r19 r20 r21 r22.
   aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,112)]
      [(word pc,312);(private,32);(adapter,32);(word 0xbae418,8)]
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_public_adapter_mc /\ read PC s=word pc /\
         read SP s=word_add sp (word 112) /\ C_ARGUMENTS [adapter;private] s /\ read X8 s=out /\
         read X29 s=fp /\ read X30 s=lr /\ read X19 s=r19 /\ read X20 s=r20 /\ read X21 s=r21 /\ read X22 s=r22 /\
         read(memory :> bytes256 private) s=raw /\
         read(memory :> bytes64(word_add adapter (word 16))) s=obj /\
         read(memory :> bytes64(word_add adapter (word 24))) s=word 0xbae3e8 /\
         read(memory :> bytes64(word 0xbae418)) s=word 0xb41bd0)
    (\s. read PC s=word 0xb41bd0 /\ read X30 s=word(pc+92) /\ read SP s=sp /\
         read X19 s=out /\ read X20 s=obj /\ read X21 s=word 0xb41bd0 /\ read X22 s=word 0xbae3e8 /\
         C_ARGUMENTS [obj;sp;word 32] s /\ read(memory :> bytes256 sp) s=dalek_clamped_scalar raw /\
         read(memory :> bytes64(word_add sp (word 64))) s=fp /\ read(memory :> bytes64(word_add sp (word 72))) s=lr /\
         read(memory :> bytes64(word_add sp (word 80))) s=r22 /\ read(memory :> bytes64(word_add sp (word 88))) s=r21 /\
         read(memory :> bytes64(word_add sp (word 96))) s=r20 /\ read(memory :> bytes64(word_add sp (word 104))) s=r19)
    (MAYCHANGE [PC;SP;X0;X1;X2;X8;X9;X10;X19;X20;X21;X22;X29;X30] ,,
     MAYCHANGE [Q0] ,, MAYCHANGE [memory :> bytes(sp,112)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;C_ARGUMENTS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY MEMORY_SPLIT_TAC (0--4) THEN
  MAP_EVERY (fun t -> MP_TAC(READ_MEMORY_MERGE_CONV 4 t) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
    [`read (memory :> bytes128(word_add private (word 1))) s0`;
     `read (memory :> bytes128(word_add private (word 15))) s0`] THEN
  ARM_STEPS_TAC CANDIDATE_PUBLIC_ADAPTER_EXEC (1--13) THEN MAP_EVERY MEMORY_SPLIT_TAC (1--4) THEN
  ARM_STEPS_TAC CANDIDATE_PUBLIC_ADAPTER_EXEC (14--21) THEN MAP_EVERY MEMORY_SPLIT_TAC (1--4) THEN
  ARM_STEPS_TAC CANDIDATE_PUBLIC_ADAPTER_EXEC (22--23) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV (READ_MEMORY_MERGE_CONV 5)) THEN ASM_REWRITE_TAC[dalek_clamped_scalar] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN BITBLAST_TAC);;
