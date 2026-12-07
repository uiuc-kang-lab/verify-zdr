(* Native prologue, per-block setup, feed-forward, branch, and return. *)
let sha512_hw_setup_mc,SHA512_HW_SETUP_EXEC,SHA512_HW_SETUP_LOADED =
  sha512_hw_slice "sha512_hw_setup" 64 32;;

let SHA512_HW_LOOP_SETUP = prove
 (`!pc kp src n initial constants.
    ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_hw_setup /\ read PC s=word pc /\
         read X1 s=word_add src (word 128) /\ read X2 s=word_add n (word 1) /\
         read X3 s=kp /\ read (memory :> bytes128 kp) s=constants /\
         sha512_registers Q0 Q1 Q2 Q3 initial s)
    (\s. read PC s=word(pc+32) /\ read X2 s=n /\
         read X1 s=(if n=word 0 then src else word_add src (word 128)) /\
         read X3 s=word_add kp (word 16) /\ read Q24 s=constants /\
         sha512_registers Q26 Q27 Q28 Q29 initial s)
    (MAYCHANGE [PC;X1;X2;X3;X4] ,, MAYCHANGE [Q24;Q26;Q27;Q28;Q29] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;sha512_registers;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ARM_SIM_TAC SHA512_HW_SETUP_EXEC (1--8) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add x n) n=x:int64`;GSYM VAL_EQ_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let sha512_input_regs = new_definition
 `sha512_input_regs msg s <=>
     read Q16 s=sha512_pair (msg 0) (msg 1) /\ read Q17 s=sha512_pair (msg 2) (msg 3) /\
     read Q18 s=sha512_pair (msg 4) (msg 5) /\ read Q19 s=sha512_pair (msg 6) (msg 7) /\
     read Q20 s=sha512_pair (msg 8) (msg 9) /\ read Q21 s=sha512_pair (msg 10) (msg 11) /\
     read Q22 s=sha512_pair (msg 12) (msg 13) /\ read Q23 s=sha512_pair (msg 14) (msg 15)`;;

let sha512_hw_open_mc,SHA512_HW_OPEN_EXEC,SHA512_HW_OPEN_LOADED =
  sha512_hw_slice "sha512_hw_open" 0 64;;

let SHA512_HW_OPEN = prove
 (`!pc ctx src sp initial msg saved.
    pc=0x45e2c0 /\ aligned 16 sp /\ nonoverlapping (sp,16) (word pc,64) /\
    nonoverlapping (sp,16) (ctx,64) /\ nonoverlapping (sp,16) (src,128)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_hw_open /\ read PC s=word pc /\
         read X0 s=ctx /\ read X1 s=src /\ read SP s=word_add sp (word 16) /\ read X29 s=saved /\
         sha512_state_at ctx initial s /\ sha512_input_at src msg s)
    (\s. read PC s=word(pc+64) /\ read SP s=sp /\ read X1 s=word_add src (word 128) /\
         read X3 s=word 0x2ff200 /\ sha512_registers Q0 Q1 Q2 Q3 initial s /\
         sha512_input_regs msg s /\ read (memory :> bytes64 sp) s=saved)
    (MAYCHANGE [PC;SP;X1;X3;X29] ,,
     MAYCHANGE [Q0;Q1;Q2;Q3;Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23] ,,
     MAYCHANGE [memory :> bytes(sp,16)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;sha512_registers;sha512_input_regs;sha512_state_at;sha512_input_at] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(fun th ->
       let v,b=dest_forall(concl th) in
       MAP_EVERY(fun i->ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] (CONV_RULE NUM_REDUCE_CONV
              (SPEC(mk_small_numeral i) th))))(0--7)) THEN
    ARM_STEPS_TAC SHA512_HW_OPEN_EXEC (1--7) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && is_comb(lhs(concl th)) && rator(lhs(concl th)) = `read X3`
      then ASSUME_TAC(CONV_RULE(RAND_CONV (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
          (REWRITE_RULE[CONJUNCT1 h] th)) else failwith "expected linked K table") THEN
    ARM_STEPS_TAC SHA512_HW_OPEN_EXEC (8--16) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[SHA512_HW_REV_PAIR;WORD_BYTEREVERSE_BYTEREVERSE;WORD_ADD_ASSOC_CONSTS] THEN
    REPEAT CONJ_TAC THEN REWRITE_TAC[sha512_pair] THEN CONV_TAC WORD_BLAST));;

let sha512_hw_feed_step_mc,SHA512_HW_FEED_STEP_EXEC,SHA512_HW_FEED_STEP_LOADED =
  sha512_hw_slice "sha512_hw_feed_step" 1984 16;;
let SHA512_HW_FEED_STEP = prove
 (`!pc initial work. ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_hw_feed_step /\ read PC s=word pc /\
         sha512_registers Q26 Q27 Q28 Q29 initial s /\ sha512_registers Q0 Q1 Q2 Q3 work s)
    (\s. read PC s=word(pc+16) /\ sha512_registers Q0 Q1 Q2 Q3 (sha512_feed_forward initial work) s)
    (MAYCHANGE [PC] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;sha512_registers;sha512_feed_forward] THEN REPEAT GEN_TAC THEN
  ARM_SIM_TAC SHA512_HW_FEED_STEP_EXEC (1--4) THEN REWRITE_TAC[SHA512_PAIR_VIEWS;GSYM sha512_pair;WORD_ADD_SYM]);;

let sha512_hw_back_mc,SHA512_HW_BACK_EXEC,SHA512_HW_BACK_LOADED =
  sha512_hw_slice "sha512_hw_branch" 2000 4;;
let SHA512_HW_BRANCH = prove
 (`!pc left. ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_hw_branch /\ read PC s=word pc /\ read X2 s=left)
    (\s. read PC s=(if left=word 0 then word(pc+4) else word_sub (word pc) (word 1936)))
    (MAYCHANGE [PC] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC SHA512_HW_BACK_EXEC [1] THEN
  ASM_REWRITE_TAC[VAL_EQ_0] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[WORD_ADD;WORD_RULE `word_sub a b=word_add a (word_neg b):int64`] THEN CONV_TAC WORD_REDUCE_CONV);;

let sha512_hw_close_mc,SHA512_HW_CLOSE_EXEC,SHA512_HW_CLOSE_LOADED =
  sha512_hw_slice "sha512_hw_close" 2004 12;;
let SHA512_HW_CLOSE = prove
 (`!pc sp ctx lr state saved.
    aligned 16 sp /\ nonoverlapping (ctx,64) (word pc,12) /\ nonoverlapping (ctx,64) (sp,16)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha512_hw_close /\ read PC s=word pc /\
         read X0 s=ctx /\ read SP s=sp /\ read X30 s=lr /\ read (memory :> bytes64 sp) s=saved /\
         sha512_registers Q0 Q1 Q2 Q3 state s)
    (\s. read PC s=lr /\ read SP s=word_add sp (word 16) /\ read X29 s=saved /\ sha512_state_at ctx state s)
    (MAYCHANGE [PC;SP;X29] ,, MAYCHANGE [memory :> bytes(ctx,64)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;sha512_registers;sha512_state_at] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC SHA512_HW_CLOSE_EXEC (1--3));;
