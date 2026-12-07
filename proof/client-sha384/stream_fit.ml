(* Pending data and the incoming bytes together occupy less than a block.
   The updater reaches one of two real memcpy call sites; both append the
   same n bytes, but return to different cursor-update instructions. *)
let sha384_update_loaded off mc = CONV_RULE NUM_REDUCE_CONV
  (SPEC `0x45d360` (GEN `pc:num` (SPEC_ALL
    (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_sha384_update_mc mc off))));;
let sha384_update_loads=map (fun (off,mc)->sha384_update_loaded off mc)
  [60,sha384_pending_mc;80,sha384_short_copy_mc;92,sha384_short_count_mc;104,sha384_fill_mc;120,sha384_buffer_block_mc;
   152,sha384_bulk_mc;176,sha384_tail_mc;
   188,sha384_tail_test_mc;192,sha384_tail_call_mc;204,sha384_count_store_mc;208,sha384_update_return_mc];;
let sha384_stream_abi=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
                       MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS];;
let sha384_stream_address=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `2 EXP 64=18446744073709551616`];;
let sha384_update_ctx_area off len =
  let goal=vsubst[mk_small_numeral off,`off:num`;mk_small_numeral len,`len:num`]
   `!base ctx:int64. nonoverlapping (ctx,216) (base,232) ==> nonoverlapping (word_add base (word off),len) (ctx,216)` in
  let area=prove(goal,REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC) in
  CONV_RULE WORD_REDUCE_CONV(SPECL[`word 0x45d360:int64`;`ctx:int64`] area);;
let sha384_stream_use th =
  let code=map(fun rule->CONJ(fst rule)TRUTH)[CLIENT_SHA384_UPDATE_EXEC;CLIENT_COPY_EXEC] in
  MP_TAC(CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE sha384_stream_abi th)) THEN
  TRY(ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC;ASM_ARITH_TAC];ALL_TAC]) THEN
  ARM_ENSURES_SUBSUBLEMMA_TAC code "s0" "s1" THEN RULE_ASSUM_TAC(REWRITE_RULE sha384_stream_address) THEN
  ASM_SIMP_TAC(READ_MEMORY_BYTES_TRIVIAL::sha384_update_loads@sha384_stream_address);;
let sha384_fit_use th=MP_TAC(CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[SOME_FLAGS] th)) THEN
  TRY(ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC;ASM_ARITH_TAC];ALL_TAC]) THEN
  ARM_ENSURES_SUBLEMMA_TAC (CONJ client_sha384_update_size TRUTH) "s0" "s1" THEN
  ASM_SIMP_TAC(WORD_ADD_0::sha384_update_loads);;

let SHA384_UPDATE_BUFFER_COPY_CALL = prove
 (`!ctx buf n u. 0<n /\ u+n<128 ==> ensures arm
   (\s. aligned_bytes_loaded s (word 0x45d360) client_sha384_update_mc /\ read PC s=word 0x45d39c /\
        read X1 s=buf /\ read X21 s=word_add ctx (word 80) /\ read X8 s=word u /\ read X20 s=word n)
   (\s. read PC s=word 0x56c2f0 /\ read X30 s=word(if u=0 then 0x45d42c else 0x45d3bc) /\
        read X0 s=word_add ctx (word(80+u)) /\ read X1 s=buf /\ read X2 s=word n)
   (MAYCHANGE [PC;X0;X2;X9;X22;X23;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  let stable=`\s:armstate. read X1 s=buf /\ read X21 s=word_add ctx (word 80) /\ read X8 s=word u /\ read X20 s=word n` in
  let cut pc tac=ENSURES_SEQUENCE_TAC (mk_small_numeral pc) stable THEN CONJ_TAC THENL [tac;ALL_TAC] in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `n<128 /\ u<128 /\ n<128-u /\ ~(n=0) /\ n<2 EXP 64` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `u=0` THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    cut 0x45d3f8 (sha384_fit_use(SPEC `0x45d39c` CLIENT_SHA384_UPDATE_PENDING_EMPTY)) THEN
    cut 0x45d41c (sha384_fit_use(SPECL[`0x45d3f8`;`n:num`] CLIENT_SHA384_UPDATE_SMALL)) THEN
    cut 0x45d420 (sha384_fit_use(REWRITE_RULE[ASSUME `~(n=0)`]
      (SPECL[`0x45d41c`;`n:num`] CLIENT_SHA384_UPDATE_TAIL_TEST))) THEN
    sha384_fit_use(SPECL[`0x45d420`;`word_add ctx (word 80):int64`;`buf:int64`;`n:num`] CLIENT_SHA384_UPDATE_TAIL_COPY);
    ASM_REWRITE_TAC[] THEN
    cut 0x45d3b0 (sha384_fit_use(REWRITE_RULE[ASSUME `n<128-u`]
      (SPECL[`0x45d39c`;`u:num`;`n:num`] CLIENT_SHA384_UPDATE_PENDING))) THEN
    sha384_fit_use(SPECL[`0x45d3b0`;`word_add ctx (word 80):int64`;`buf:int64`;`u:num`;`n:num`]
        CLIENT_SHA384_UPDATE_PENDING_COPY) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]]);;

let SHA384_UPDATE_BUFFER_COUNT_RETURN = prove
 (`!ctx sp lr n u. u+n<128 /\ aligned 16 sp /\ nonoverlapping (ctx,216) (sp,64) /\
      nonoverlapping (ctx,216) (word 0x45d360,232) ==> ensures arm
   (\s. aligned_bytes_loaded s (word 0x45d360) client_sha384_update_mc /\
        read PC s=word(if u=0 then 0x45d42c else 0x45d3bc) /\
        read X19 s=ctx /\ read X20 s=word n /\ read SP s=sp /\
        read (memory :> bytes64(word_add sp (word 8))) s=lr /\ read (memory :> bytes32(word_add ctx (word 208))) s=word u)
   (\s. read PC s=lr /\ read X0 s=word 1 /\ read SP s=word_add sp (word 64) /\
        read (memory :> bytes32(word_add ctx (word 208))) s=word(u+n))
   (MAYCHANGE [PC;SP;X0;X8;X19;X20;X21;X22;X23;X29;X30] ,,
    MAYCHANGE [memory :> bytes(word_add ctx (word 208),4)] ,, MAYCHANGE [events])`,
  let cut=`\s:armstate. read SP s=sp /\ read (memory :> bytes64(word_add sp (word 8))) s=lr /\
              read (memory :> bytes32(word_add ctx (word 208))) s=word(u+n)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(sha384_update_ctx_area 204 4) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ENSURES_SEQUENCE_TAC `0x45d430` cut THEN CONJ_TAC THENL
   [ASM_CASES_TAC `u=0` THENL
      [ASM_REWRITE_TAC[ADD_CLAUSES] THEN sha384_fit_use(SPECL[`0x45d42c`;`ctx:int64`;`n:num`] CLIENT_SHA384_UPDATE_SET_USED);
       ASM_REWRITE_TAC[] THEN ENSURES_SEQUENCE_TAC `0x45d42c`
         `\s:armstate. read X19 s=ctx /\ read X20 s=word(u+n) /\ read SP s=sp /\
                      read (memory :> bytes64(word_add sp (word 8))) s=lr` THEN CONJ_TAC THENL
        [sha384_fit_use(SPECL[`0x45d3bc`;`ctx:int64`;`u:num`;`n:num`] CLIENT_SHA384_UPDATE_SHORT_COUNT);
         sha384_fit_use(SPECL[`0x45d42c`;`ctx:int64`;`u+n`] CLIENT_SHA384_UPDATE_SET_USED)]];
    sha384_fit_use(SPECL[`0x45d430`;`sp:int64`;`lr:int64`] CLIENT_SHA384_UPDATE_RETURN)]);;
