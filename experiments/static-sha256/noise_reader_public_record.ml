
let CANDIDATE_NOISE_READER_WRONG_LENGTH =
  let regs=mk_abs(`s:armstate`,noise_reader_public_regs) in
  GEN_ALL(prove(vsubst[regs,`regs:armstate->bool`]
   `aligned 16 sp /\ ~(n=word 48:int64) /\
     ALLPAIRS nonoverlapping [(word_add sp (word 560),96);(out,1)] [(word pc,2136);(state,64)] /\
     nonoverlapping (word_add sp (word 560),96) (out,1) ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s=word pc /\
           read SP s=word_add sp (word 656) /\ read X0 s=out /\ read X5 s=n /\ regs s /\
           read(memory :> bytes(state,64)) s=oldstate)
      (\s. read PC s=originalX30 /\ read SP s=word_add sp (word 656) /\ regs s /\
           read(memory :> bytes8 out) s=word 0 /\ read(memory :> bytes(state,64)) s=oldstate)
      (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 560),96);memory :> bytes(out,1)])`,
    BETA_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC NOISE_READER_PUBLIC_FRONT_EXEC (1--11) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0;WORD_SUB_EQ_0;ASSUME `~(n=word 48:int64)`]) THEN
    ARM_STEPS_TAC NOISE_READER_LENGTH_ERROR_EXEC (12--13) THEN
    ARM_STEPS_TAC NOISE_READER_PUBLIC_RET_EXEC (14--21) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC noise_reader_public_arithmetic THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_NOISE_READER_VALID_RECORD_ENTRY =
  let regs=mk_abs(`s:armstate`,noise_reader_public_regs) and slots=mk_abs(`s:armstate`,noise_reader_public_slots) in
  GEN_ALL(prove(vsubst[regs,`regs:armstate->bool`;slots,`slots:armstate->bool`]
   `pc=0xb06660 /\ aligned 16 sp /\ ALLPAIRS nonoverlapping
       [(word_add sp (word 560),96);(word_add sp (word 128),32)] [(word pc,2136);(packet,48)]
      ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s=word pc /\
           read SP s=word_add sp (word 656) /\ regs s /\
           C_ARGUMENTS [out;adapter;state;secret;packet;word 48] s /\
           read(memory :> bytes256 packet) s=peer /\ read(memory :> bytes128(word_add packet (word 32))) s=tag)
      (\s. read PC s=word 0xb0ec5c /\ read SP s=sp /\ read X29 s=word_add sp (word 560) /\
           read X30 s=word(pc+96) /\ read X19 s=out /\ read X20 s=state /\ read X21 s=packet /\
           read X22 s=adapter /\ read X23 s=secret /\ read X8 s=word_add sp (word 160) /\
           C_ARGUMENTS [adapter;word_add state (word 32);word 32;word_add sp (word 128);word 32] s /\
           read(memory :> bytes256(word_add sp (word 128))) s=peer /\ read(memory :> bytes128(word_add packet (word 32))) s=tag /\ slots s)
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X8;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE [Q0;Q1] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 560),96);memory :> bytes(word_add sp (word 128),32)])`,
    BETA_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;C_ARGUMENTS;SOME_FLAGS;NOISE_READER_WORD256;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN DISCH_THEN(fun guards->let phys=CONJUNCT1 guards in
    STRIP_ASSUME_TAC(CONJUNCT2 guards) THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC NOISE_READER_PUBLIC_FRONT_EXEC (1--24) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC (phys::noise_reader_public_arithmetic) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[])));;
