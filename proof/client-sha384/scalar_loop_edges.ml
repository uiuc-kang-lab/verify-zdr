let scalar_reload_mc,SCALAR_RELOAD_EXEC,SCALAR_RELOAD_LOADED =
  sha512_scalar_cut "sha512_scalar_reload" 80 20;;

let SHA512_SCALAR_RELOAD = prove
 (`!pc src fp kp first second k0 state.
    nonoverlapping (word_add fp (word 112),8) (word pc,20) ==>
    ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_scalar_reload /\ read PC s=word pc /\
         read X1 s=src /\ read X29 s=fp /\ read X30 s=kp /\
         sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 state s /\
         read (memory :> bytes64 src) s=word_bytereverse first /\
         read (memory :> bytes64(word_add src (word 8))) s=word_bytereverse second /\
         read (memory :> bytes64 kp) s=k0)
    (\s. read PC s=word(pc+20) /\ read X1 s=word_add src (word 16) /\
         read X30 s=word_add kp (word 8) /\ read X19 s=k0 /\
         read X3 s=first /\ read X4 s=word_bytereverse second /\
         read X28 s=sha512_scalar_cache state /\
         read (memory :> bytes64(word_add fp (word 112))) s=word_add src (word 16))
    (MAYCHANGE [PC;X1;X3;X4;X19;X28;X30] ,,
     MAYCHANGE [memory :> bytes(word_add fp (word 112),8)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;sha512_scalar_state;sha512_scalar_cache] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ARM_SIM_TAC SCALAR_RELOAD_EXEC (1--5) THEN
  ASM_REWRITE_TAC[WORD_BYTEREVERSE_BYTEREVERSE;
                  WORD_RULE `word_add (word_sub x y) y=x:int64`]);;

let scalar_open_mc,SCALAR_OPEN_EXEC,SCALAR_OPEN_LOADED =
  sha512_scalar_cut "sha512_scalar_open" 16 64;;

let sha512_scalar_open_tac =
  REWRITE_TAC[FORALL_PAIR_THM;SHA512_SCALAR_MEMORY;sha512_scalar_memory;sha512_scalar_state] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC SCALAR_OPEN_EXEC (1--15) THEN
    FIRST_X_ASSUM(fun th->
      if is_eq(concl th) && is_comb(lhs(concl th)) && rator(lhs(concl th)) = `read X30`
      then ASSUME_TAC(CONV_RULE(RAND_CONV(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
        (REWRITE_RULE[CONJUNCT1 h] th)) else failwith "expected linked K table") THEN
    ARM_STEPS_TAC SCALAR_OPEN_EXEC [16] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV));;

let SHA512_SCALAR_OPEN = prove
 (`!pc ctx src sp lr count initial.
    pc=0x45d490 /\ aligned 16 sp /\ nonoverlapping (sp,160) (word pc,64) /\
    nonoverlapping (sp,160) (ctx,64)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_scalar_open /\ read PC s=word pc /\
         read X0 s=ctx /\ read X1 s=src /\ read X2 s=count /\ read X30 s=lr /\
         read SP s=word_add sp (word 160) /\ sha512_state_at ctx initial s)
    (\s. read PC s=word(pc+64) /\ read SP s=sp /\ read X29 s=word_add sp (word 32) /\
         read X2 s=word_add src (word_shl count 7) /\ read X30 s=word 0x2ff200 /\
         sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 initial s /\
         read (memory :> bytes64(word_add sp (word 40))) s=lr /\
         read (memory :> bytes64(word_add sp (word 128))) s=ctx /\
         read (memory :> bytes64(word_add sp (word 136))) s=word_add src (word_shl count 7))
    (MAYCHANGE [PC;SP;X2;X20;X21;X22;X23;X24;X25;X26;X27;X29;X30] ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 32),112)] ,, MAYCHANGE [events])`,
  sha512_scalar_open_tac);;
let SHA512_SCALAR_OPEN_SAVED = prove
  (sha512_scalar_abi_statement true SHA512_SCALAR_OPEN,sha512_scalar_open_tac);;

let scalar_feed_step_mc,SCALAR_FEED_STEP_EXEC,SCALAR_FEED_STEP_LOADED =
  sha512_scalar_cut "sha512_scalar_feed_step" 3520 84;;

let SHA512_SCALAR_FEED_STEP = prove
 (`!pc ctx sp src limit kp initial work.
    nonoverlapping (ctx,64) (word pc,84) /\ nonoverlapping (ctx,64) (sp,160)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_scalar_feed_step /\ read PC s=word pc /\
         read X29 s=word_add sp (word 32) /\ read SP s=sp /\ read X30 s=word_add kp (word 648) /\
         read (memory :> bytes64(word_add sp (word 128))) s=ctx /\
         read (memory :> bytes64(word_add sp (word 136))) s=limit /\
         read (memory :> bytes64(word_add sp (word 144))) s=src /\
         sha512_state_at ctx initial s /\ sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 work s)
    (\s. read PC s=word(pc+84) /\ read X0 s=ctx /\
         read X1 s=word_add src (word 112) /\ read X2 s=limit /\ read X30 s=kp /\
         (read ZF s <=> word_add src (word 112)=limit) /\
         sha512_state_at ctx (sha512_feed_forward initial work) s /\
         sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 (sha512_feed_forward initial work) s)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X20;X21;X22;X23;X24;X25;X26;X27;X30] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(ctx,64)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;SHA512_SCALAR_MEMORY;sha512_scalar_memory;sha512_scalar_state;sha512_feed_forward;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SCALAR_FEED_STEP_EXEC (1--21) THEN
  ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y=x:int64`;WORD_ADD_SYM;VAL_EQ]);;

let scalar_back_mc,SCALAR_BACK_EXEC,SCALAR_BACK_LOADED =
  sha512_scalar_cut "sha512_scalar_back" 3604 4;;
let SHA512_SCALAR_BACK = prove
 (`!pc done. ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_scalar_back /\ read PC s=word pc /\ (read ZF s <=> done))
    (\s. read PC s=(if done then word(pc+4) else word_sub (word pc) (word 3524)))
    (MAYCHANGE [PC] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC SCALAR_BACK_EXEC [1] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_ADD;WORD_RULE `word_sub x y=word_add x (word_neg y):int64`] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let scalar_close_mc,SCALAR_CLOSE_EXEC,SCALAR_CLOSE_LOADED =
  sha512_scalar_cut "sha512_scalar_close" 3608 32;;

let sha512_scalar_close_tac =
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SCALAR_CLOSE_EXEC (1--8);;

let SHA512_SCALAR_CLOSE = prove
 (`!pc sp lr. aligned 16 sp ==>
    ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_scalar_close /\ read PC s=word pc /\
         read X29 s=word_add sp (word 32) /\ read SP s=sp /\
         read (memory :> bytes64(word_add sp (word 40))) s=lr)
    (\s. read PC s=lr /\ read SP s=word_add sp (word 160))
    (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
     MAYCHANGE [events])`,sha512_scalar_close_tac);;
let SHA512_SCALAR_CLOSE_RESTORED = prove
  (sha512_scalar_abi_statement false SHA512_SCALAR_CLOSE,sha512_scalar_close_tac);;

let sha512_scalar_loop_state = new_definition
 `sha512_scalar_loop_state n src ctx sp lr blocks initial i s <=>
      read X0 s=ctx /\ read X1 s=word_add src (word(128*i)) /\
      read X2 s=word_add src (word(128*n)) /\ read X30 s=word 0x2ff200 /\
      read SP s=sp /\ read X29 s=word_add sp (word 32) /\
      read (memory :> bytes64(word_add sp (word 40))) s=lr /\
      read (memory :> bytes64(word_add sp (word 128))) s=ctx /\
      read (memory :> bytes64(word_add sp (word 136))) s=word_add src (word(128*n)) /\
      (0<i ==> (read ZF s <=> i=n)) /\
      sha512_state_at ctx (sha512_stream_state blocks initial i) s /\
      sha512_scalar_state X20 X21 X22 X23 X24 X25 X26 X27 (sha512_stream_state blocks initial i) s`;;

let SHA512_SCALAR_STREAM_LIMIT = prove
 (`!src:int64. !n. word_add src (word_shl (word n) 7)=word_add src (word(128*n))`,
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[WORD_SHL_WORD] THEN
  REWRITE_TAC[MULT_SYM;ARITH_RULE `2 EXP 7=128`]);;
