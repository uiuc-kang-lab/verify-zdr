(* On success the returned variant embeds its two symmetric-state words,
   private key, public key and the 32-byte deployment binding. *)
let responder_split_lanes =
  ASSUM_LIST(fun facts -> EVERY(mapfilter(fun th ->
    let halves=GEN_REWRITE_RULE I [el 1(CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] th in
    STRIP_ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[WORD_ADD_ASSOC_CONSTS] halves))) facts));;

let responder_join_lanes state offsets =
  ASSUM_LIST(fun facts -> EVERY(map(fun off ->
    let addr=vsubst[mk_small_numeral off,`off:num`] `word_add sp (word off):int64` in
    let reg=ISPECL[`memory:(armstate,int64->byte)component`;addr;state]
      (el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)) in
    ASSUME_TAC(CONV_RULE (RAND_CONV(REWRITE_CONV facts))
      (CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[WORD_ADD_ASSOC_CONSTS] reg)))) offsets));;

let CANDIDATE_RESPONDER_INITIAL_RETURN = prove
 (`!pc sp out private binding sk pub bind ck digest lr. aligned 16 sp /\
    nonoverlapping(sp,544)(out,401) /\
    ALLPAIRS nonoverlapping [(sp,544);(out,401)] [(word pc,668);(private,32);(binding,32)]
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_build_responder_mc /\
         read PC s=word(pc+168) /\ read SP s=sp /\ read X29 s=word_add sp(word 480) /\
         read X22 s=word_add sp(word 64) /\ read X21 s=private /\ read X20 s=binding /\ read X19 s=out /\
         read(memory :> bytes256 private) s=sk /\ read(memory :> bytes256 binding) s=bind /\
         read(memory :> bytes256(word_add sp(word 288))) s=pub /\
         read(memory :> bytes256(word_add sp(word 320))) s=ck /\
         read(memory :> bytes256(word_add sp(word 352))) s=digest /\
         read(memory :> bytes64(word_add sp(word 488))) s=lr)
    (\s. read PC s=lr /\ read SP s=word_add sp(word 544) /\
         read(memory :> bytes8(word_add out(word 400))) s=word 1 /\
         read(memory :> bytes256(word_add out(word 56))) s=ck /\
         read(memory :> bytes256(word_add out(word 88))) s=digest /\
         read(memory :> bytes256(word_add out(word 120))) s=sk /\
         read(memory :> bytes256(word_add out(word 152))) s=pub /\
         read(memory :> bytes256(word_add out(word 184))) s=bind /\
         read(memory :> bytes256(word_add out(word 336))) s=pub /\
         read(memory :> bytes256(word_add out(word 368))) s=bind)
    (MAYCHANGE [PC;SP;X8;X19;X20;X21;X22;X28;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3;Q4] ,,
     MAYCHANGE [memory :> bytes(word_add sp(word 64),416);memory :> bytes(out,401)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[ALL;ALLPAIRS;CONJUNCT1 READ_MEMORY_BYTESIZED_UNSPLIT;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `adapter_tail:int64` `read(memory :> bytes64(word_add sp (word 56)))` THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_BUILD_RESPONDER_EXEC (1--56) THEN
  responder_split_lanes THEN responder_join_lanes `s56:armstate` [256] THEN
  ARM_STEPS_TAC CANDIDATE_BUILD_RESPONDER_EXEC (57--59) THEN
  responder_split_lanes THEN responder_join_lanes `s59:armstate` [112;128;144;160;176;192;208;224;240] THEN
  ARM_STEPS_TAC CANDIDATE_BUILD_RESPONDER_EXEC (60--92) THEN
  ENSURES_FINAL_STATE_TAC THEN responder_split_lanes THEN
  ASM_REWRITE_TAC[el 1(CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);WORD_ADD_ASSOC_CONSTS;ARITH] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let CANDIDATE_RESPONDER_PUBLIC_KEY_CALL = prove
 (`!pc sp receiver out private binding dh lr. aligned 16 sp /\ ~(dh=word 0) /\
    ALLPAIRS nonoverlapping [(sp,544);(receiver,64)] [(word pc,668)] /\
    nonoverlapping(sp,544)(receiver,64)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_build_responder_mc /\ read PC s=word pc /\
         read SP s=word_add sp(word 544) /\ read X30 s=lr /\ read X0 s=receiver /\ read X1 s=private /\
         read X3 s=binding /\ read X8 s=out /\ read(memory :> bytes64(word_add receiver(word 8))) s=dh)
    (\s. read PC s=word(pc+27788) /\ read SP s=sp /\ read X29 s=word_add sp(word 480) /\
         read X30 s=word(pc+84) /\ read X8 s=word_add sp(word 288) /\
         C_ARGUMENTS [word_add sp(word 8);private] s /\
         read X19 s=out /\ read X20 s=binding /\ read X21 s=private /\ read X22 s=word_add sp(word 64) /\
         read(memory :> bytes64(word_add sp(word 8))) s=dh /\
         read(memory :> bytes64(word_add sp(word 488))) s=lr /\
         read(memory :> bytes64(word_add receiver(word 8))) s=word 0)
    (MAYCHANGE [PC;SP;X0;X8;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,,
     MAYCHANGE [memory :> bytes(word_add sp(word 480),64);memory :> bytes(word_add sp(word 8),56);
                memory :> bytes(word_add receiver(word 8),8)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[ALL;ALLPAIRS;C_ARGUMENTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_BUILD_RESPONDER_EXEC (1--10) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0;ASSUME `~(dh:int64=word 0)`]) THEN ARM_STEPS_TAC CANDIDATE_BUILD_RESPONDER_EXEC (11--21) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV));;
