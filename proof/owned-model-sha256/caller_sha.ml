(* The comparison uses X23 for the expected bytes and X22 for the result.
   Carry their actual stack spills through both calls to native compression. *)
let OWNED_DIGEST_ENTER_BANKED =
  prove(vsubst [mk_abs(`sp:int64`,owned_loader_frame),`fr:int64->armstate->armstate->bool`]
   `!pc sp dst src k lr out expected. pc=0xb07e10 /\ aligned 16 sp /\ 0<k /\ 64*k < 2 EXP 63 /\
      nonoverlapping (sp,352) (word pc,356) /\ nonoverlapping (sp,352) (word 0x202d18:int64,16) /\ nonoverlapping (sp,352) (word 0x202d28:int64,16)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) owned_digest_mc /\ read PC s=word pc /\
           read SP s=word_add sp(word 352) /\ C_ARGUMENTS [dst;src;word(64*k)] s /\ read X30 s=lr /\ read X22 s=out /\ read X23 s=expected /\
           read(memory :> bytes128(word 0x202d18)) s=word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
           read(memory :> bytes128(word 0x202d28)) s=word 0x5be0cd191f83d9ab9b05688c510e527f)
      (\s. read PC s=word(pc+260716) /\ read SP s=sp /\ C_ARGUMENTS [sp;src;word k] s /\
           read X30 s=word(pc+124) /\ read X19 s=dst /\ read X20 s=word 0 /\
           read X21 s=src /\ read X22 s=sp /\ read X23 s=word(64*k) /\
           read(memory :> bytes64(word_add sp(word 320))) s=out /\
           read(memory :> bytes64(word_add sp(word 312))) s=expected /\
           read(memory :> bytes64(word_add sp(word 296))) s=lr /\
           read(memory :> bytes64(word_add sp(word 32))) s=word k /\
           sha256_state_at sp (sha256_chain sha256_standard_iv 0 0) s)
      (fr sp)`,
  BETA_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC `k:num` OWNED_DIGEST_BLOCK_COUNT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS;CONJUNCT1 sha256_chain;
    sha256_standard_iv;MAP;sha256_state_at] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  UNDISCH_THEN `pc=0xb07e10` (fun base ->
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC OWNED_DIGEST_EXEC (1--9) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rator(lhs(concl th)) = `read X8`
    then ASSUME_TAC(CONV_RULE (RAND_CONV(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
                       (REWRITE_RULE[base] th)) else failwith "IV pointer") THEN
  SUBGOAL_THEN `read(memory :> bytes128(word_add (word 0x202d18) (word 16))) s9 = word 0x5be0cd191f83d9ab9b05688c510e527f` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ARM_STEPS_TAC OWNED_DIGEST_EXEC (10--21) THEN MEMORY_SPLIT_TAC 1 THEN MEMORY_SPLIT_TAC 2 THEN ARM_STEPS_TAC OWNED_DIGEST_EXEC (22--29) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_REDUCE_CONV) THEN TRY REFL_TAC));;

let OWNED_DIGEST_RETURN_BANKED = prove
 (`!pc sp dst lr v out expected.
   aligned 16 sp /\ nonoverlapping (dst,32) (sp,352) /\
   nonoverlapping (dst,32) (word pc,356)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) owned_digest_mc /\
         read PC s = word(pc+316) /\ read SP s = sp /\ read X19 s = dst /\
         read(memory :> bytes64(word_add sp (word 296))) s = lr /\
         read(memory :> bytes64(word_add sp(word 320))) s=out /\
         read(memory :> bytes64(word_add sp(word 312))) s=expected /\
         sha256_state_at (word_add sp (word 112)) v s)
    (\s. read PC s = lr /\ read X22 s=out /\ read X23 s=expected /\ read SP s = word_add sp (word 352) /\
         read(memory :> bytes(dst,32)) s = sha256_digest_num v)
    (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X28;X29;X30] ,, MAYCHANGE [Q0;Q1] ,,
     MAYCHANGE [memory :> bytes(dst,32)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_PAIR_THM;GSYM SHA256_DIGEST_VALUE;sha256_digest_at] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[sha256_pack4;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] o
              MATCH_MP SHA256_STATE_PACKED) THEN
  ARM_STEPS_TAC OWNED_DIGEST_EXEC (1--10) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[sha256_pack4] THEN REPEAT CONJ_TAC THEN
  CONV_TAC WORD_REDUCE_CONV THEN BITBLAST_TAC);;

let OWNED_DIGEST_BLOCK_BANKED =
  let pc=`0xb07e10` and compress=`0xb4787c` and copy=`0xb8d220` and clear=`0xb8d3b0` in
  let obj=`word_add sp(word 112):int64` and padded=`word_add sp(word 152):int64`
  and length=`word_bytereverse(word(512*k):int64)` in
  let body=`num_of_bytelist msg` and first=`sha256_chain sha256_standard_iv (num_of_bytelist msg) k` in
  let word n=mk_comb(`word:num->int64`,mk_small_numeral n) in
  let ret n=word(0xb07e10+n) in
  let lastblock=`128+2 EXP 448*val(word_bytereverse(word(512*k):int64))` in
  let final=mk_comb(mk_comb(mk_comb(`sha256_chain`,mk_comb(`sha256_words`,first)),lastblock),`1`) in
  let calls=[
    SPECL [pc;`sp:int64`;`dst:int64`;`src:int64`;`k:num`;`lr:int64`;`out:int64`;`expected:int64`] OWNED_DIGEST_ENTER_BANKED;
    SPECL [compress;`cs:int64`;`sp:int64`;`src:int64`;`k:num`;ret 124;`sha256_standard_iv`;body] CANDIDATE_SHA256_COMPRESS_BLOCKS;
    SPECL [pc;`sp:int64`;`src:int64`;`word(64*k):int64`] OWNED_DIGEST_LAST_COPY_CALL;
    SPECL [copy;`word_add sp(word 40):int64`;`word_add src(word(64*k)):int64`;ret 140] OWNED_DIGEST_EMPTY_COPY;
    SPECL [pc;`sp:int64`;`dst:int64`;`k:num`;first] OWNED_DIGEST_ZERO_MARK;
    SPECL [`63`;clear;`word_add sp(word 153):int64`;ret 240] CANDIDATE_MEMSET_BOUNDED_ZERO;
    SPECL [pc;`sp:int64`;length] OWNED_DIGEST_ZERO_LENGTH;
    SPECL [compress;`cs:int64`;obj;padded;`1`;ret 316;mk_comb(`sha256_words`,first);lastblock] CANDIDATE_SHA256_COMPRESS_BLOCKS;
    SPECL [pc;`sp:int64`;`dst:int64`;`lr:int64`;final;`out:int64`;`expected:int64`] OWNED_DIGEST_RETURN_BANKED] in
  let lengths=map fst [OWNED_DIGEST_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;CANDIDATE_COMPRESS_EXEC] in
  let rules=[owned_digest_images;owned_digest_layout;C_ARGUMENTS;ALLPAIRS;ALL;
    SHA_STREAM_CODE_IMAGE;SHA256_CHAIN_INITIAL_WORDS;SHA256_MEM_FIELDS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
    SPEC body (prove
      (`!n. sha256_chain sha256_standard_iv n 0 = sha256_chain sha256_standard_iv 0 0`,
       REWRITE_TAC[CONJUNCT1 sha256_chain]))] @ candidate_compress_abi @ lengths in
  let reduce=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
  let norm th=REWRITE_RULE rules (CONV_RULE reduce (REWRITE_RULE rules th)) in
  let call n th=let th=norm th in MP_TAC th THEN
    (if is_imp(concl th) then ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
       (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC);ALL_TAC] else ALL_TAC) THEN
    ARM_BIGSTEP_TAC OWNED_DIGEST_EXEC ("s"^string_of_int n) THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  prove
   (`!cs sp dst src k lr msg out expected.
      0 < k /\ LENGTH msg=64*k /\ 64*k < 2 EXP 63 /\ owned_digest_layout cs sp src (64*k) dst
      ==> ensures arm
       (\s. owned_digest_images s /\ read PC s=word 0xb07e10 /\ read SP s=word_add sp(word 352) /\
            C_ARGUMENTS [dst;src;word(64*k)] s /\ read X30 s=lr /\ read X22 s=out /\ read X23 s=expected /\
            read(memory :> bytes(src,64*k)) s=num_of_bytelist msg)
       (\s. read PC s=lr /\ read X22 s=out /\ read X23 s=expected /\ read SP s=word_add sp(word 352) /\
            read(memory :> bytes(dst,32)) s=sha256_digest_num(sha256_message_state sha256_standard_iv msg))
       (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X28;X29;X30] ,,
        MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(cs,176);memory :> bytes(sp,352);memory :> bytes(dst,32)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC reduce THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SPECL [`msg:byte list`;`k:num`] OWNED_DIGEST_ALIGNED_MESSAGE] THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb07e10) owned_digest_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::lengths) THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY (fun (n,th)->call n th) (zip(1--9) calls) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;

