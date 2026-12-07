(* The scalar path spills message words below its saved-register frame.
   The three joins follow entry, the 80 scalar rounds and final feed-forward. *)
let CLIENT_SHA512_SCALAR_ONE_BLOCK = prove
 (`!pc ctx src sp lr a b c d e f g h msg.
    pc=0x45d480 /\ aligned 16 sp /\ nonoverlapping (sp,160) (word pc,3640) /\
    nonoverlapping (sp,160) (ctx,64) /\ nonoverlapping (sp,160) (src,128) /\
    nonoverlapping (sp,160) (word 0x2ff200,648) /\ nonoverlapping (ctx,64) (word pc,3640)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_sha512_scalar_mc /\ read PC s=word(pc+16) /\
         read X0 s=ctx /\ read X1 s=src /\ read X2 s=word 1 /\ read X30 s=lr /\
         read SP s=word_add sp (word 160) /\ sha512_state_at ctx ((a,b,c,d),(e,f,g,h)) s /\
         sha512_input_at src msg s /\ sha512_fips_constants_at s /\
         read (memory :> bytes64(word 0x2ff480)) s=word 0)
    (\s. read PC s=lr /\ read SP s=word_add sp (word 160) /\
         sha512_state_at ctx (sha512_fips_block ((a,b,c,d),(e,f,g,h)) msg) s)
    (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;
                X16;X17;X30] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,160); memory :> bytes(ctx,64)] ,,
     MAYCHANGE [events])`,
  let initial = `((a:int64,b:int64,c:int64,d:int64),(e:int64,f:int64,g:int64,h:int64))` in
  let num = mk_small_numeral in
  let normalize th = REWRITE_RULE[WORD_ADD_0](CONV_RULE NUM_REDUCE_CONV
    (REWRITE_RULE[GSYM ADD_ASSOC;WORD_ADD_ASSOC_CONSTS;GSYM WORD_ADD] th)) in
  let by_name theorem args =
    let th=SPEC_ALL theorem in
    INST(map (fun (name,tm)->tm,find(fun v -> fst(dest_var v)=name) (frees(concl th))) args) th in
  let enter = normalize(by_name SHA512_SCALAR_ENTRY_SAVED
    ["pc",`pc+16`;"count",`word 1:int64`;"initial",initial;"w0",`msg 0:int64`;"w1",`msg 1:int64`]) in
  let run = normalize(INST [`word 0x2ff200:int64`,`kp:int64`;`sha512_fips_k:num->int64`,`k:num->int64`;
                   initial,`initial:(int64#int64#int64#int64)#(int64#int64#int64#int64)`]
      (SPEC_ALL CLIENT_SHA512_SCALAR_80_ROUNDS)) in
  let fips = CONV_RULE NUM_REDUCE_CONV(SPECL [num 40;`sha512_fips_k:num->int64`;`msg:num->int64`;initial]
    SHA512_SCALAR_PAIR_WORK) in
  let final = REWRITE_RULE[SOME_FLAGS;WORD_ADD_ASSOC_CONSTS](by_name SHA512_SCALAR_FEED_RESTORED
    ["pc",`pc+3520`;"src",`word_add src (word 16):int64`;"initial",initial;"work",rand(concl fips)]) in
  let fact th = ASSUME_TAC(normalize th) in
  let words rule tm count =
    let pairs=REWRITE_RULE[rule] (ASSUME tm) in
    MAP_EVERY (fun i->let pair=normalize(SPEC(num i) pairs) in
      MAP_EVERY fact (CONJUNCTS(REWRITE_RULE[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);
                                             SHA512_PAIR_VIEWS] pair))) (0--(count-1)) in
  let constant_nonoverlap i =
    let goal=vsubst[num(8*i),`offset:num`] `!base sp:int64. nonoverlapping (sp,160) (base,648)
         ==> nonoverlapping (word_add base (word offset),8) (sp,160)` in
    let sub=prove(goal,REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC) in
    ASSUME_TAC(CONV_RULE WORD_REDUCE_CONV (MATCH_MP(SPECL[`word 0x2ff200:int64`;`sp:int64`]sub)
      (ASSUME `nonoverlapping(sp:int64,160) (word 0x2ff200,648)`))) in
  let exec=scalar_dispatch_size,[||] in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN(fun h ->
   let pc_again = CONJUNCT1 h in
   STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
   MAP_EVERY(fun j->ENSURES_PRESERVED_TAC ("saved"^string_of_int j) (mk_const("X"^string_of_int j,[]))) (19--29) THEN
   ENSURES_INIT_TAC "s0" THEN
   words sha512_input_at `sha512_input_at src msg s0` 8 THEN
   words sha512_fips_constants_at `sha512_fips_constants_at s0` 40 THEN
   MAP_EVERY constant_nonoverlap (0--80) THEN
   MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[SHA512_SCALAR_MEMORY;sha512_scalar_memory]
     (ASSUME `sha512_state_at ctx ((a,b,c,d),(e,f,g,h)) s0`))) THEN
   MP_TAC enter THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC;
        REWRITE_TAC[pc_again] THEN CONV_TAC NUM_REDUCE_CONV];ALL_TAC] THEN
   ARM_BIGSTEP_TAC exec "s1" THEN TRY(ASM_SIMP_TAC[SCALAR_ENTRY_LOADED] THEN NO_TAC) THEN
   MP_TAC(REWRITE_RULE[fips] run) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC;REWRITE_TAC[SHA512_SCALAR_LOOP_CONSTANTS]];
     ALL_TAC] THEN
   ARM_BIGSTEP_TAC exec "s2" THEN TRY(
     REPEAT CONJ_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
     ASM_REWRITE_TAC[WORD_ADD_0] THEN NO_TAC) THEN
   MP_TAC final THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
   ARM_BIGSTEP_TAC exec "s3" THEN TRY(ASM_SIMP_TAC[SCALAR_FEED_LOADED;SHA512_SCALAR_MEMORY;sha512_scalar_memory] THEN
      CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[sha512_fips_block]));;
