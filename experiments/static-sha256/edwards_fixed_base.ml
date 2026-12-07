(* The fixed-base wrapper transfers the complete 160-byte extended Edwards
   basepoint (X,Y,Z,T) from read-only data and clamps its owned scalar. *)
let candidate_fixed_base_mc = define_word_list "candidate_fixed_base_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_MUL_BASE_CLAMPED_BIN")));;
let CANDIDATE_FIXED_BASE_EXEC = ARM_MK_EXEC_RULE candidate_fixed_base_mc;;
let edwards_basepoint_chunks =
 [`word 0x000412a4b4f6592a00062d608f25d51a:int128`;
  `word 0x0001ff60527118fe00075b7171a4b31d:int128`;
  `word 0x0006666666666658000216936d3cd6e5:int128`;
  `word 0x00019999999999990004cccccccccccc:int128`;
  `word 0x00066666666666660003333333333333:int128`;
  `word 0x00000000000000000000000000000001:int128`;
  `word 0x00000000000000000000000000000000:int128`;
  `word 0x00068ab3a5b7dda30000000000000000:int128`;
  `word 0x0002af8df483c27e00000eea2a5eadbb:int128`;
  `word 0x00067875f0fd78b7000332b375274732:int128`];;
let edwards_fixed_base_reads base =
 list_mk_conj(mapi(fun i chunk ->
    let offset=mk_small_numeral(i*16) in let p=if i=0 then base else
       vsubst[base,`p:int64`;offset,`k:num`] `word_add p (word k):int64` in
    vsubst [p,`p:int64`;chunk,`q:int128`] `read(memory :> bytes128 p) s = (q:int128)`) edwards_basepoint_chunks);;
let CANDIDATE_FIXED_BASE_ENTRY =
 let s=`s:armstate` in
 let pre=mk_abs(s,mk_conj(
  `aligned_bytes_loaded s (word pc) candidate_fixed_base_mc /\ read PC s=word pc /\
   read SP s=word_add sp (word 384) /\ read X0 s=seed /\ read X8 s=out /\ read X19 s=r19 /\
   read X28 s=r28 /\ read X29 s=fp /\ read X30 s=lr /\ read(memory :> bytes256 seed) s = raw`,
   edwards_fixed_base_reads `table:int64`)) in
 let post=mk_abs(s,mk_conj(
  `read PC s=word(pc+7436) /\ read SP s=sp /\ read X1 s=sp /\ read X0 s=word_add sp (word 192) /\
   read X8 s=word_add sp (word 32) /\ read X19 s=out /\ read X30 s=word(pc+120) /\
   read(memory :> bytes256 sp) s=dalek_clamped_scalar raw /\
   read(memory :> bytes256 seed) s=dalek_clamped_scalar raw /\
   read(memory :> bytes64(word_add sp (word 352))) s=fp /\ read(memory :> bytes64(word_add sp (word 360))) s=lr /\
   read(memory :> bytes64(word_add sp (word 368))) s=r28 /\ read(memory :> bytes64(word_add sp (word 376))) s=r19`,
   edwards_fixed_base_reads `word_add sp (word 192):int64`)) in
 GEN_ALL(prove(vsubst [pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `pc=0xb4555c /\ table=word(pc+18446744073709091508) /\ aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,384);(seed,32)] [(word pc,148);(table,160)] /\
   nonoverlapping (sp,384) (seed,32) ==> ensures arm P Q
    (MAYCHANGE [PC;SP;X0;X1;X8;X9;X10;X11;X19;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,,
     MAYCHANGE [memory :> bytes(sp,384);memory :> bytes(seed,32)] ,, MAYCHANGE [events])`,
  DISCH_THEN(fun g-> let loc,rest=CONJ_PAIR g in
    let norm=REWRITE_RULE[loc;WORD_ADD_ASSOC_CONSTS;GSYM WORD_ADD;GSYM WORD_SUB] in
    STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] rest) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `(a+b)+c=a+(b+c)`] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ENSURES_INIT_TAC "s0" THEN
    POP_ASSUM_LIST(fun hs -> let scalar,other=partition(fun h->is_eq(concl h) && rhs(concl h)=`raw:int256`) hs in
      MAP_EVERY ASSUME_TAC scalar THEN MAP_EVERY MEMORY_SPLIT_TAC (0--4) THEN MAP_EVERY ASSUME_TAC (rev other)) THEN
    ARM_STEPS_TAC CANDIDATE_FIXED_BASE_EXEC (1--6) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM (ASSUME `table:int64=word(pc+18446744073709091508)`)]) THEN
    ARM_STEPS_TAC CANDIDATE_FIXED_BASE_EXEC (7--19) THEN
    MAP_EVERY(fun p -> MP_TAC(READ_MEMORY_MERGE_CONV 4 p) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
      [`read(memory :> bytes128 seed) s19`;`read(memory :> bytes128(word_add seed (word 16))) s19`] THEN
    ARM_STEPS_TAC CANDIDATE_FIXED_BASE_EXEC (20--30) THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;dalek_clamped_scalar;WORD_ADD_ASSOC_CONSTS] THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) o norm) THEN
    REWRITE_TAC[loc;GSYM WORD_ADD;GSYM WORD_SUB] THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST)));;
let CANDIDATE_FIXED_BASE_TO_MONT = prove
 (`!pc sp out. ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_fixed_base_mc /\ read PC s=word(pc+120) /\ read SP s=sp /\ read X19 s=out)
   (\s. read PC s=word(pc+5260) /\ read X0 s=word_add sp (word 32) /\ read X8 s=out /\ read X30 s=word(pc+132))
   (MAYCHANGE [PC;X0;X8;X30] ,, MAYCHANGE [events])`,
 REPEAT GEN_TAC THEN ARM_SIM_TAC CANDIDATE_FIXED_BASE_EXEC (1--3));;
let CANDIDATE_FIXED_BASE_RET = prove
 (`!pc sp fp lr r28 r19. aligned 16 sp ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_fixed_base_mc /\ read PC s=word(pc+132) /\ read SP s=sp /\
       read(memory :> bytes64(word_add sp (word 352))) s=fp /\ read(memory :> bytes64(word_add sp (word 360))) s=lr /\
       read(memory :> bytes64(word_add sp (word 368))) s=r28 /\ read(memory :> bytes64(word_add sp (word 376))) s=r19)
   (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp (word 384) /\ read X19 s=r19 /\ read X28 s=r28 /\ read X29 s=fp)
   (MAYCHANGE [PC;SP;X19;X28;X29;X30] ,, MAYCHANGE [events])`,
 REPEAT GEN_TAC THEN DISCH_TAC THEN ARM_SIM_TAC CANDIDATE_FIXED_BASE_EXEC (1--4));;
let CANDIDATE_FIXED_BASE_ENTRY_LINKED =
 let fixed=INST[`word 0xad5010:int64`,`table:int64`;`0xb4555c`,`pc:num`] (SPEC_ALL CANDIDATE_FIXED_BASE_ENTRY) in
 let here=prove(`word(0xb4555c+18446744073709091508):int64=word 0xad5010`,
    REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV) in
 GEN_ALL(REWRITE_RULE[here;ARITH] fixed);;
