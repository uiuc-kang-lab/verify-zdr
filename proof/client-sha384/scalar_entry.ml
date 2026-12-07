let scalar_entry_mc,SCALAR_ENTRY_EXEC,SCALAR_ENTRY_LOADED =
  sha512_scalar_cut "client_sha512_scalar_entry" 16 84;;

let sha512_scalar_entry_tac =
  REWRITE_TAC[FORALL_PAIR_THM;SHA512_SCALAR_MEMORY;sha512_scalar_memory;sha512_scalar_state;sha512_scalar_cache] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (fun eqs ->
    STRIP_ASSUME_TAC(CONJUNCT2 eqs) THEN REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC SCALAR_ENTRY_EXEC (1--15) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && is_comb(lhs(concl th)) && rator(lhs(concl th)) = `read X30`
      then ASSUME_TAC(CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
        (REWRITE_RULE[CONJUNCT1 eqs] th)) else failwith "expected the scalar K table") THEN
    ARM_STEPS_TAC SCALAR_ENTRY_EXEC (16--21) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_BYTEREVERSE_BYTEREVERSE] THEN
    CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV));;

let CLIENT_SHA512_SCALAR_ENTRY = prove
 (`!pc ctx src sp lr count initial w0 w1.
    pc=0x45d490 /\ aligned 16 sp /\
    nonoverlapping (sp,160) (word pc,84) /\ nonoverlapping (sp,160) (ctx,64) /\
    nonoverlapping (sp,160) (src,16) /\ nonoverlapping (sp,160) (word 0x2ff200,8)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_sha512_scalar_entry /\ read PC s=word pc /\
         read X0 s=ctx /\ read X1 s=src /\ read X2 s=count /\ read X30 s=lr /\
         read SP s=word_add sp (word 160) /\ sha512_state_at ctx initial s /\
         read (memory :> bytes64 src) s=word_bytereverse w0 /\
         read (memory :> bytes64(word_add src (word 8))) s=word_bytereverse w1 /\
         read (memory :> bytes64(word 0x2ff200)) s=sha512_fips_k 0)
    (\s. read PC s=word(pc+84) /\ read SP s=sp /\ read X29 s=word_add sp (word 32) /\
         read X1 s=word_add src (word 16) /\ read X30 s=word 0x2ff208 /\
         read X19 s=sha512_fips_k 0 /\ read X3 s=w0 /\ read X4 s=word_bytereverse w1 /\
         read X28 s=sha512_scalar_cache initial /\
         sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 initial s /\
         read (memory :> bytes64(word_add sp (word 40))) s=lr /\
         read (memory :> bytes64(word_add sp (word 128))) s=ctx /\
         read (memory :> bytes64(word_add sp (word 136))) s=word_add src (word_shl count 7) /\
         read (memory :> bytes64(word_add sp (word 144))) s=word_add src (word 16))
    (MAYCHANGE [PC;SP;X1;X2;X3;X4;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 32),120)] ,, MAYCHANGE [events])`,
  sha512_scalar_entry_tac);;
