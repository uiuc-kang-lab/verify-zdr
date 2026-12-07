let CANDIDATE_CHACHA20_STREAM_GENERATE_TAIL = prove
 (`!pc sp core dst len rest v.
    pc=0xb44cd4 /\ ~(val rest=0) /\ aligned 16 sp /\
    ALLPAIRS nonoverlapping [(word_sub sp (word 16),16);(core,129)] [(word pc,908);(word 0xb44118,576)] /\
    nonoverlapping (word_sub sp (word 16),16) (core,129) ==>
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s=word(pc+420) /\
           aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
           read SP s=sp /\ read X19 s=core /\ read X20 s=dst /\ read X21 s=len /\ read X22 s=rest /\
           chacha20_words_at core v s)
      (\s. read PC s=word(pc+440) /\ read SP s=sp /\ read X19 s=core /\ read X20 s=dst /\
           read X21 s=len /\ read X22 s=rest /\ read X23 s=word_and len (word 0x7fffffffffffffc0) /\
           chacha20_words_at (word_add core (word 64)) (chacha20_block v) s /\
           read (memory :> bytes32(word_add core (word 48))) s=word_add (chacha20_counter v) (word 1))
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X23;X30] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(word_add core (word 64),64);memory :> bytes(word_add core (word 48),4);
                  memory :> bytes(word_sub sp (word 16),16)] ,, MAYCHANGE [events])`,
  let rules=[SNOW_STREAM_BLOCK_IMAGE;CHACHA20_MEMORY_WORD_FIELDS;SOME_FLAGS] in
  REPEAT GEN_TAC THEN REWRITE_TAC(ALL::ALLPAIRS::rules) THEN
  DISCH_THEN(fun pre->let fix=CONJUNCT1 pre in STRIP_ASSUME_TAC(CONJUNCT2 pre) THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_STREAM_EMPTY_CALL_EXEC [1] THEN ARM_STEPS_TAC SNOW_STREAM_PARTIAL_EXEC (2--5) THEN
  SUBGOAL_THEN `word(pc+18446744073709548612):int64 = word 0xb44118` ASSUME_TAC THENL
   [REWRITE_TAC[fix] THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV);ALL_TAC] THEN
  MP_TAC(SPECL [`0xb44118`;`word_sub sp (word 16):int64`;`core:int64`;`word_add core (word 64):int64`;
    mk_var("v",fst(dest_fun_ty(type_of `chacha20_block`)));`word(pc+440):int64`;`core:int64`] CANDIDATE_CHACHA20_BLOCK) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
  REWRITE_TAC(rules@[WORD_RULE `word_add (word_sub sp (word 16)) (word 16):int64 = sp`]) THEN
  ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s6" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
