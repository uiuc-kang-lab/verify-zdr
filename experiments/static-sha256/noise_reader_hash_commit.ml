(* The short native SHA adapter receives the previous transcript and wire tag.
   Its 32 output bytes become the second half of the returned Noise state. *)
let NOISE_READER_DIGEST_WORD = prove
 (`!p s. read (memory :> bytes256 p) s = word(read (memory :> bytes(p,32)) s)`,
  REWRITE_TAC[bytes256;READ_COMPONENT_COMPOSE;asword;through;read]);;

let NOISE_READER_SAVED_CK_BYTES =
  GEN_ALL(CONV_RULE (ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) (SPEC_ALL noise_reader_saved_ck));;

let noise_reader_hash_commit hash digest =
  let sp = `word_add ms (word 528):int64` in
  let hash=INST [`adapter:int64`,`receiver:int64`;`shaobj:int64`,`obj:int64`;`word_add ms (word 912):int64`,`out:int64`;
       `word_add ms (word 688):int64`,`left:int64`;`word_add packet (word 32):int64`,`right:int64`;
       `word(0xb06660+1204):int64`,`lr:int64`] (SPEC_ALL hash) in
  let value=mk_icomb(`word:num->256 word`,digest) in
  let commit=INST [sp,`sp:int64`;value,`digest:256 word`;`option:int64`,`out:int64`] (SPEC_ALL CANDIDATE_NOISE_READER_COMMIT_TRANSCRIPT) in
  let hg,he=dest_imp(concl hash) and _,ce=dest_imp(concl commit) in
  let h,args=strip_comb he in let s,old=dest_abs(el 1 args) in
  let caller=vsubst[s,`s:armstate`;sp,`sp:int64`] `aligned_bytes_loaded s (word 0xb06660) cipher_read_handshake_mc /\
    read X29 s=word_add sp (word 560) /\ read X20 s=state /\ read X19 s=option /\
    noise_reader_saved_ck ck sp s /\ read(memory :> bytes64(word_add sp (word 568))) s=lr /\
    read(memory :> bytes256(word_add sp (word 128))) s=peer` in
  let geom=`ALLPAIRS nonoverlapping [(ms:int64,1184);(option,33);(state,64);(shaobj,105)] [(word 0xb06660:int64,2136)] /\
            ALLPAIRS nonoverlapping [(ms,1184)] [(option,33);(state,64);(shaobj,105)] /\
            ALLPAIRS nonoverlapping [(shaobj,105)] [(state,64);(option,33)] /\ nonoverlapping (state,64) (option,33) /\ aligned 16 ms` in
  let regs=`MAYCHANGE [PC;SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
            MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(ms,1184);memory :> bytes(shaobj,105);
            memory :> bytes(state,64);memory :> bytes(option,33)]` in
  let goal=mk_imp(mk_conj(hg,geom),list_mk_comb(h,[hd args;mk_abs(s,mk_conj(old,caller));el 2(snd(strip_comb ce));regs])) in
  let rules=[ALLPAIRS;ALL;C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
             MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;NOISE_READER_SAVED_CK_BYTES;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let apply name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ARM_BIGSTEP_TAC NOISE_READER_AUTH_STATUS_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    apply "s1" hash THEN
    SUBGOAL_THEN (vsubst[value,`val256:256 word`] `read(memory :> bytes256(word_add ms (word 912))) s1 = val256`) ASSUME_TAC THENL
      [ASM_REWRITE_TAC[NOISE_READER_DIGEST_WORD];ALL_TAC] THEN
    apply "s2" commit THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;

let CANDIDATE_NOISE_READER_HASH_COMMIT =
  noise_reader_hash_commit CANDIDATE_HASH_32_16_MESSAGE
    `sha256_digest_num(sha256_message_state sha256_standard_iv (APPEND lmsg rmsg))`;;

let CANDIDATE_NOISE_READER_HASH_COMMIT_WORDS =
  let th=INST [`bytelist_of_num 32 (val(ad:int256))`,`lmsg:byte list`;
               `bytelist_of_num 16 (val(tag:int128))`,`rmsg:byte list`]
    (SPEC_ALL CANDIDATE_NOISE_READER_HASH_COMMIT) in
  GEN_ALL(SIMP_RULE[candidate_hash_short_domain;LENGTH_BYTELIST_OF_NUM;NUM_OF_BYTELIST_OF_NUM;
    ARITH_RULE `256 EXP 32 = 2 EXP 256`;ARITH_RULE `256 EXP 16 = 2 EXP 128`;
    VAL_BOUND_256;VAL_BOUND_128;MOD_LT;HASH_TRANSCRIPT_READ_WORDS;VAL_EQ;GSYM noise_handshake_transcript_hash] th);;
