(* A multi-block call re-enters the block-loading instructions with the
   chained state in registers and memory, the next source and the first K
   constant. The 128-byte caller-save frame stays in place. *)
let CLIENT_SHA512_SCALAR_FEED_NEXT = prove
 (`!pc ctx sp src limit kp initial work.
    ~(word_add src (word 112)=limit) /\ nonoverlapping (ctx,64) (word pc,120) /\
    nonoverlapping (ctx,64) (sp,160)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_sha512_scalar_feed /\ read PC s=word pc /\
         read X29 s=word_add sp (word 32) /\ read SP s=sp /\ read X30 s=word_add kp (word 648) /\
         read (memory :> bytes64(word_add sp (word 128))) s=ctx /\
         read (memory :> bytes64(word_add sp (word 136))) s=limit /\
         read (memory :> bytes64(word_add sp (word 144))) s=src /\
         sha512_state_at ctx initial s /\ sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 work s)
    (\s. read PC s=word_sub (word pc) (word 3440) /\ read X0 s=ctx /\
         read X1 s=word_add src (word 112) /\ read X2 s=limit /\ read X30 s=kp /\
         sha512_state_at ctx (sha512_feed_forward initial work) s /\
         sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 (sha512_feed_forward initial work) s)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X20;X21;X22;X23;X24;X25;X26;X27;X30] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(ctx,64)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;SHA512_SCALAR_MEMORY;sha512_scalar_memory;sha512_scalar_state;sha512_feed_forward;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SCALAR_FEED_EXEC (1--22) THEN
  ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y=x:int64`;WORD_ADD_SYM] THEN
  REWRITE_TAC[WORD_ADD;WORD_RULE `word_sub x y = word_add x (word_neg y):int64`] THEN CONV_TAC WORD_REDUCE_CONV THEN
  ASM_REWRITE_TAC[VAL_EQ]);;
