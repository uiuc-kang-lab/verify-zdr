(* The SHA adapter's two caller slices are the prior transcript and the new
   authentication tag. Its digest becomes the second half of the Noise state. *)
let CANDIDATE_NOISE_WRITER_TRANSCRIPT_RETURN =
  let ms = `word_sub sp (word 528):int64` in
  let out = `word_add sp (word 192):int64` and left = `word_add sp (word 32):int64`
  and right = `word_add sp (word 224):int64` in
  let hash = INST [ms,`ms:int64`;`shaobj:int64`,`obj:int64`;out,`out:int64`;
    left,`left:int64`;right,`right:int64`;`word(0xb06eb8+596):int64`,`lr:int64`]
    (SPEC_ALL CANDIDATE_HASH_32_16_WORDS) in
  let emit = SPECL [`0xb06eb8`;`sp:int64`;`state:int64`;`dst:int64`;`pub:int256`;`tag:int128`;
    `ck:int256`;`noise_handshake_transcript_hash ad tag`;`lr:int64`] CANDIDATE_NOISE_WRITER_EMIT_RETURN in
  let hguard,hth = dest_imp(concl hash) and eguard,eth = dest_imp(concl emit) in
  let _,hargs = strip_comb hth and _,eargs = strip_comb eth in
  let pre = el 1 hargs and post = el 2 eargs in
  let s,old = dest_abs pre in
  let p = mk_abs(s,mk_conj(old,
    `aligned_bytes_loaded s (word 0xb06eb8) cipher_write_handshake_mc /\
      read X19 s = state /\ read X20 s = dst /\ read X29 s = word_add sp (word 304) /\
      read (memory :> bytes64(word_add sp (word 312))) s = lr /\
      read (memory :> bytes256 sp) s = pub /\ read (memory :> bytes256(word_add sp (word 96))) s = ck`)) in
  let f = list_mk_icomb ",," [el 3 hargs;el 3 eargs] in
  let guard = list_mk_conj[hguard;eguard;
    `ALLPAIRS nonoverlapping [(word_sub (sp:int64) (word 528),528);(shaobj,105)]
      [(word 0xb06eb8,1364);(sp,400)]`] in
  let code = AEAD_FINAL_CODE_IMAGE `cipher_write_handshake_mc:byte list`
    (CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` cipher_write_handshake_mc),[||]) in
  let rules = [code;C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
    MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;ALLPAIRS;ALL;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
    WORD_RULE `word_add (word_sub a (word 528)) (word 528):int64=a`;
    WORD_RULE `word_add (word_sub a (word 528)) (word 432):int64=word_sub a (word 96)`] in
  let goal = mk_imp(guard,list_mk_comb(fst(strip_comb hth),[hd hargs;p;post;f])) in
  let norm th = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th) in
  let invoke st th = MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC NOISE_WRITER_RECORD_EXEC st THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[code];ALL_TAC] THEN invoke "s1" hash THEN invoke "s2" emit THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
