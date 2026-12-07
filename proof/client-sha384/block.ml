(* Retain the saved chaining value in four explicit SIMD registers while the
   inner 80 rounds run. Each physical add at the end consumes one pair. *)
let sha512_saved_vectors = new_definition
 `sha512_saved_vectors ((a,b,c,d),(e,f,g,h)) =
     (sha512_pair a b,sha512_pair c d,sha512_pair e f,sha512_pair g h)`;;
let SHA512_SAVED_READS = prove
 (`!st s. sha512_registers Q26 Q27 Q28 Q29 st s <=>
    read Q26 s = FST(sha512_saved_vectors st) /\
    read Q27 s = FST(SND(sha512_saved_vectors st)) /\
    read Q28 s = FST(SND(SND(sha512_saved_vectors st))) /\
    read Q29 s = SND(SND(SND(sha512_saved_vectors st)))`,
  REWRITE_TAC[FORALL_PAIR_THM;sha512_registers;sha512_saved_vectors;FST;SND]);;

let CLIENT_SHA512_HW_ONE_BLOCK = prove
 (`!pc ctx src sp lr initial msg.
    pc = 0x45e2c0 /\ aligned 16 sp /\
    nonoverlapping (sp,16) (ctx,64) /\ nonoverlapping (sp,16) (word pc,2016) /\
    nonoverlapping (sp,16) (src,128) /\ nonoverlapping (sp,16) (word 0x2ff200,640) /\
    nonoverlapping (ctx,64) (word pc,2016)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_sha512_hardware_mc /\ read PC s = word pc /\
           read X0 s = ctx /\ read X1 s = src /\ read X2 s = word 1 /\ read X30 s = lr /\
           read SP s = word_add sp (word 16) /\ sha512_state_at ctx initial s /\
           sha512_input_at src msg s /\ sha512_fips_constants_at s)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 16) /\
           sha512_state_at ctx (sha512_fips_block initial msg) s)
      (MAYCHANGE [PC;SP;X1;X2;X3;X4;X29] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23;Q24;Q25;Q26;Q27;Q28;Q29] ,,
       MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(sp,16); memory :> bytes(ctx,64)] ,, MAYCHANGE [events])`,
  let initial = `initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)` in
  let msg = `msg:num->int64` in
  let enter = SPECL [`pc:num`;`ctx:int64`;`src:int64`;`sp:int64`;`lr:int64`;initial;msg]
    (REWRITE_RULE[SOME_FLAGS] SHA512_HW_INPUT_ENTRY) in
  let run = INST [`word 0x2ff200:int64`,`kp:int64`;`sha512_fips_k:num->int64`,`k:num->int64`]
    (SPEC_ALL CLIENT_SHA512_HW_COMPOSED_ROUNDS) in
  let result = SPECL [`pc+1984`;`ctx:int64`;`sp:int64`;`lr:int64`;initial;
    `sha512_pair_work sha512_fips_k msg initial 40`] SHA512_HW_FEED_RETURN in
  let exec = sha512_hardware_size,[||] in
  let initial_words = map (fun i ->
    CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC REWRITE_CONV[COND_CLAUSES]))
      (INST [mk_small_numeral i,`t:num`] sha512_message_word)) (0--15) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h ->
  let pc_link = CONJUNCT1 h in
  STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ENSURES_INIT_TAC "s0" THEN
  let constants = REWRITE_RULE[sha512_fips_constants_at]
    (ASSUME `sha512_fips_constants_at s0`) in
  let table = ASSUME `nonoverlapping (sp:int64,16) (word 0x2ff200,640)` in
  let table_slice i =
    let goal = vsubst [mk_small_numeral(16*i),`off:num`]
      `!base sp:int64. nonoverlapping (sp,16) (base,640)
          ==> nonoverlapping (word_add base (word off),16) (sp,16)` in
    let subset = prove(goal,REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC) in
    ASSUME_TAC(CONV_RULE WORD_REDUCE_CONV
      (MATCH_MP (SPECL [`word 0x2ff200:int64`;`sp:int64`] subset) table)) in
  MAP_EVERY table_slice (1--39) THEN
  MAP_EVERY (fun i -> ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] (CONV_RULE NUM_REDUCE_CONV
    (REWRITE_RULE[WORD_ADD] (SPEC(mk_small_numeral i) constants)))))
    (0--39) THEN
  MP_TAC enter THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [ACCEPT_TAC pc_link; FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC];ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s1" THENL
   [ASM_SIMP_TAC[REWRITE_RULE[ADD_CLAUSES] SHA512_HW_ENTRY_LOADED];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SHA512_SAVED_READS]) THEN
  MP_TAC run THEN ARM_BIGSTEP_TAC exec "s2" THENL
   [ASM_REWRITE_TAC((WORD_RULE `word_add (word 0x2ff200) (word 16) = word 0x2ff210:int64`)::initial_words) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0];
    ALL_TAC] THEN
  MP_TAC result THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [ACCEPT_TAC pc_link; FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC];ALL_TAC] THEN
  ARM_BIGSTEP_TAC exec "s3" THENL
   [ASM_SIMP_TAC[SHA512_HW_FEED_LOADED;SHA512_SAVED_READS];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[sha512_fips_block]));;
