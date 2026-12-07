(* Some(zero) takes the distinct two-buffer erasure path. The output None
   preserves the previous Noise state and restores the external caller. *)
let CANDIDATE_NOISE_READER_DH_ZERO_RESTORE =
  let regs=mk_abs(`s:armstate`,noise_reader_public_regs)
  and slots=mk_abs(`s:armstate`,noise_reader_public_slots) in
  GEN_ALL(prove(vsubst[regs,`regs:armstate->bool`;slots,`slots:armstate->bool`]
    `aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,656);(out,1)] [(word pc,2136);(state,64)] /\
       nonoverlapping (sp,656) (out,1)
     ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\ read PC s=word(pc+1148) /\
          read SP s=sp /\ read X19 s=out /\ slots s /\
          read(memory :> bytes(state,64)) s=oldstate)
     (\s. read PC s=originalX30 /\ read SP s=word_add sp (word 656) /\ regs s /\
          read(memory :> bytes8 out) s=word 0 /\ read(memory :> bytes512(word_add sp (word 160))) s=word 0 /\
          read(memory :> bytes(state,64)) s=oldstate)
     (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 160),64);memory :> bytes(out,1)])`,
    BETA_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC NOISE_DH_READER_REJECT_EXEC (1--2) THEN ARM_STEPS_TAC NOISE_DH_READER_WIPE_EXEC (3--74) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC noise_reader_public_arithmetic THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC (READ_MEMORY_SPLIT_CONV 6) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV));;
