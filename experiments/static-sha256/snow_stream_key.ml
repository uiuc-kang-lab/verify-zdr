(* The block-zero request is 32 bytes. The wrapper runs two iterations of
   the 16-byte SIMD XOR loop, writes 32 to its cursor and restores its caller. *)
let SNOW_STREAM_PARTIAL_EXEC =
  cipher_caller_exec aead_stream_apply_mc "snow_stream_partial_mc" 424 116;;

let CANDIDATE_SNOW_STREAM_COPY_KEY = prove
 (`!pc core dst a b c d.
    nonoverlapping (dst,32) (word pc,908) /\ nonoverlapping (dst,32) (core,129)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s = word(pc+440) /\
           read X19 s = core /\ read X20 s = dst /\ read X21 s = word 32 /\
           read X22 s = word 32 /\ read X23 s = word 0 /\
           read (memory :> bytes64(word_add core (word 64))) s = a /\
           read (memory :> bytes64(word_add core (word 72))) s = b /\
           read (memory :> bytes64(word_add core (word 80))) s = c /\
           read (memory :> bytes64(word_add core (word 88))) s = d /\
           read (memory :> bytes64 dst) s = word 0 /\
           read (memory :> bytes64(word_add dst (word 8))) s = word 0 /\
           read (memory :> bytes64(word_add dst (word 16))) s = word 0 /\
           read (memory :> bytes64(word_add dst (word 24))) s = word 0)
      (\s. read PC s = word(pc+880) /\ read (memory :> bytes64 dst) s = a /\
           read (memory :> bytes64(word_add dst (word 8))) s = b /\
           read (memory :> bytes64(word_add dst (word 16))) s = c /\
           read (memory :> bytes64(word_add dst (word 24))) s = d)
      (MAYCHANGE [PC;X8;X9;X10;X11;X12] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE [memory :> bytes(dst,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN ARM_SIM_TAC SNOW_STREAM_PARTIAL_EXEC (1--30) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let snow_chacha_row = new_definition
 `snow_chacha_row (a:int32,b:int32,c:int32,d:int32):int128 =
    word_join (word_join d c:int64) (word_join b a:int64)`;;

let snow_key_raw = new_definition `snow_key_raw v = snow_chacha_row(FST(chacha20_block v))`;;
let snow_key_pad = new_definition `snow_key_pad v = snow_chacha_row(FST(SND(chacha20_block v)))`;;

let SNOW_CHACHA_ROW_FIELDS = prove
 (`!row:int32#int32#int32#int32.
    snow_chacha_row row =
      word_join (word_join (SND(SND(SND row))) (FST(SND(SND row))):int64)
                (word_join (FST(SND row)) (FST row):int64)`,
  REWRITE_TAC[FORALL_PAIR_THM;snow_chacha_row]);;

let CANDIDATE_SNOW_STREAM_KEY_TAIL = prove
 (`!pc core dst v.
    nonoverlapping (dst,32) (word pc,908) /\ nonoverlapping (dst,32) (core,129)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s = word(pc+440) /\
           read X19 s = core /\ read X20 s = dst /\ read X21 s = word 32 /\
           read X22 s = word 32 /\ read X23 s = word 0 /\
           chacha20_words_at (word_add core (word 64)) (chacha20_block v) s /\
           read (memory :> bytes256 dst) s = word 0)
      (\s. read PC s = word(pc+880) /\ read (memory :> bytes128 dst) s = snow_key_raw v /\
           read (memory :> bytes128(word_add dst (word 16))) s = snow_key_pad v)
      (MAYCHANGE [PC;X8;X9;X10;X11;X12] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE [memory :> bytes(dst,32)] ,, MAYCHANGE [events])`,
  let expand = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let merge k tm = CONV_RULE (RAND_CONV(REWRITE_CONV expand THENC NUM_REDUCE_CONV))
                            (READ_MEMORY_MERGE_CONV k tm) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS;CHACHA20_MEMORY_WORD_FIELDS] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN RULE_ASSUM_TAC(REWRITE_RULE expand) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `read (memory :> bytes256 dst) s0`
    then STRIP_ASSUME_TAC(CONV_RULE (READ_MEMORY_SPLIT_CONV 2 THENC WORD_REDUCE_CONV) th)
    else failwith "zero key buffer") THEN
  (fun g ->
    let ptr i = list_mk_comb(`word_add:int64->int64->int64`,[`core:int64`;mk_comb(`word:num->int64`,mk_small_numeral i)]) in
    let halves = map (fun i -> let tm = subst[ptr i,`address:int64`]
       `read (memory :> bytes64 address) s0` in
       CONV_RULE (RAND_CONV(REWRITE_CONV(map snd (fst g)))) (merge 1 tm)) [64;72;80;88] in
    (MAP_EVERY ASSUME_TAC halves THEN MP_TAC(SPECL
      ([`pc:num`;`core:int64`;`dst:int64`] @ map (rhs o concl) halves) CANDIDATE_SNOW_STREAM_COPY_KEY)) g) THEN
  ASM_REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC SNOW_STREAM_PARTIAL_EXEC "s1" THEN
  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[snow_key_raw;snow_key_pad;SNOW_CHACHA_ROW_FIELDS] THEN
  CONV_TAC (ONCE_DEPTH_CONV (READ_MEMORY_MERGE_CONV 1)) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let SNOW_STREAM_BULK_IMAGE = AEAD_FINAL_CODE_IMAGE `candidate_chacha_apply_mc:byte list` CANDIDATE_CHACHA_BULK_OUTPUT_EXEC;;
let SNOW_STREAM_BLOCK_IMAGE = AEAD_FINAL_CODE_IMAGE `candidate_chacha_block_mc:byte list` CANDIDATE_CHACHA_SAVE_EXEC;;

let CANDIDATE_SNOW_STREAM_BLOCK_ZERO_WITH_FMOV =
  let native = prove
 (`!pc sp core dst v lr.
    pc = 0xb44cd4 /\ aligned 16 sp /\ chacha20_fmov_contract 0xb44118 /\
    ALLPAIRS nonoverlapping [(sp,96);(word_sub sp (word 176),176);(core,129);(dst,32)]
      [(word pc,908);(word 0xb44358,872);(word 0xb44118,576)] /\
    ALLPAIRS nonoverlapping [(sp,96);(word_sub sp (word 176),176)] [(core,129);(dst,32)] /\
    nonoverlapping (core,129) (dst,32)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read PC s = word pc /\
           aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\
           aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
           read SP s = word_add sp (word 96) /\ C_ARGUMENTS [core;dst;word 32] s /\ read X30 s = lr /\
           chacha20_words_at core v s /\ read (memory :> bytes32(word_add core (word 48))) s = word 0 /\
           read (memory :> bytes8(word_add core (word 128))) s = word 0 /\ read (memory :> bytes256 dst) s = word 0)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 96) /\
           read (memory :> bytes128 dst) s = snow_key_raw v /\
           read (memory :> bytes128(word_add dst (word 16))) s = snow_key_pad v /\
           read (memory :> bytes32(word_add core (word 48))) s = word_add (chacha20_counter v) (word 1) /\
           read (memory :> bytes8(word_add core (word 128))) s = word 32)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(sp,96);memory :> bytes(word_sub sp (word 176),176);memory :> bytes(word_sub sp (word 16),16);
                  memory :> bytes(word_add core (word 48),4);memory :> bytes(word_add core (word 64),64);
                  memory :> bytes(word_add core (word 128),1);memory :> bytes(dst,32)] ,, MAYCHANGE [events])`,
  let sim = ARM_STEPS_TAC in
  let addr x y fix = SUBGOAL_THEN (mk_eq(x,y)) ASSUME_TAC THENL
      [REWRITE_TAC[fix] THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV);ALL_TAC] in
  let rules = [SOME_FLAGS;SNOW_STREAM_BULK_IMAGE;SNOW_STREAM_BLOCK_IMAGE;CHACHA20_MEMORY_WORD_FIELDS] in
  REPEAT GEN_TAC THEN REWRITE_TAC([ALL;ALLPAIRS;C_ARGUMENTS] @ rules) THEN
  DISCH_THEN(fun pre -> let fix = CONJUNCT1 pre in STRIP_ASSUME_TAC(CONJUNCT2 pre) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("saved_" ^ fst(dest_const c)) c)
    [`X19`;`X20`;`X21`;`X22`;`X23`;`X29`] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `FST(SND(SND(SND (v:(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32))))):int32 = word 0`
    (fun zero -> ASSUME_TAC zero THEN sim AEAD_STREAM_START_EXEC (1--13) THEN sim AEAD_STREAM_LIMIT_EXEC (14--16) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `read PC s16`
      then ASSUME_TAC(CONV_RULE (RAND_CONV (WORD_REDUCE_CONV THENC NUM_REDUCE_CONV)) (REWRITE_RULE[zero] th)) else failwith "counter check")) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  sim AEAD_STREAM_EMPTY_CALL_EXEC (17--23) THEN
  addr `word(pc+18446744073709549188):int64` `word 0xb44358:int64` fix THEN
  MP_TAC(SPECL [`0xb44358`;`word_sub sp (word 176):int64`;`word_add sp (word 8):int64`;`word(pc+420):int64`]
    CANDIDATE_CHACHA20_BULK_EMPTY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
  REWRITE_TAC(rules@[WORD_RULE `word_add (word_sub sp (word 176)) (word 176):int64 = sp`;
    WORD_RULE `word_add (word_add sp (word 8)) (word 16):int64 = word_add sp (word 24)`]) THEN
  ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s24" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  sim AEAD_STREAM_EMPTY_CALL_EXEC [25] THEN sim SNOW_STREAM_PARTIAL_EXEC (26--29) THEN
  addr `word(pc+18446744073709548612):int64` `word 0xb44118:int64` fix THEN
  MP_TAC(SPECL [`0xb44118`;`word_sub sp (word 16):int64`;`core:int64`;`word_add core (word 64):int64`;
    mk_var("v",fst(dest_fun_ty(type_of `chacha20_block`)));`word(pc+440):int64`;`core:int64`] CANDIDATE_CHACHA20_BLOCK_WITH_FMOV) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
  REWRITE_TAC(rules@[WORD_RULE `word_add (word_sub sp (word 16)) (word 16):int64 = sp`]) THEN
  ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s30" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`core:int64`;`dst:int64`;mk_var("v",fst(dest_fun_ty(type_of `chacha20_block`)))] CANDIDATE_SNOW_STREAM_KEY_TAIL) THEN
  ANTS_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN REWRITE_TAC rules THEN
  ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s31" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  sim AEAD_STREAM_RETURN_EXEC (32--38) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[])) in
  REWRITE_RULE[] (SPEC `0xb44cd4` native);;
