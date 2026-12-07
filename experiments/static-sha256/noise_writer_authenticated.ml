(* From the upper cipher dispatch, check the 48 wire bytes and the new
   symmetric state at the original writer return. The native key-retirement
   store survives the transcript computation and the caller's cleanup. *)
let CANDIDATE_NOISE_WRITER_AUTHENTICATED_RETURN =
  let before = SPEC_ALL CANDIDATE_NOISE_WRITER_CIPHER_HASH_ENTRY in
  let after = INST [`word_join (hi:int128) (lo:int128):int256`,`ad:int256`;
    `snow_handshake_tag k (word 0) lo hi`,`tag:int128`]
    (SPEC_ALL CANDIDATE_NOISE_WRITER_TRANSCRIPT_RETURN) in
  let before_guard,b = dest_imp(concl before) and after_guard,a = dest_imp(concl after) in
  let _,first = strip_comb b and _,last = strip_comb a in
  let s,pre = dest_abs(el 1 first) and t,post = dest_abs(el 2 last) in
  let pre = mk_abs(s,mk_conj(pre,
    `candidate_hmac_value_domain receiver shaobj s /\
      read (memory :> bytes256 sp) s = pub /\ read (memory :> bytes256(word_add sp (word 96))) s = ck /\
      read (memory :> bytes64(word_add sp (word 312))) s = lr`)) in
  let post = mk_abs(t,mk_conj(post,vsubst[t,`s:armstate`] `read (memory :> bytes256 obj) s = word 0`)) in
  let geometry =
    `ALLPAIRS nonoverlapping [(word_sub (sp:int64) (word 1040),1040);(sp,400);(obj,32)]
      [(word 0xb0ec5c,272);(word 0xb4282c,36);(word 0xb42750,220);(word 0xb42850,492);
       (word 0xb8d220,188);(word 0xb8d3b0,128);(word 0xb4787c,7880);(word 0x200600,16);
       (word 0x202d18,16);(word 0x202d28,16);(receiver,40)] /\
     ALLPAIRS nonoverlapping [(obj,32)]
       [(word_sub sp (word 528),528);(sp,400);(shaobj,105);(state,64);(dst,48)]` in
  let programs = [candidate_hash_mc;sha256_reset_mc;sha_input_mc;sha_result_mc;
                  candidate_memcpy_mc;candidate_memset_mc;candidate_compress_mc;cipher_write_handshake_mc] in
  let lengths = map (fun mc -> CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc)) programs in
  let rules = [HASH_SHORT_STATIC_CODE;
    SHA_STREAM_CODE_IMAGE;C_ARGUMENTS;ALLPAIRS;ALL;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
    MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
    WORD_RULE `word_add (word_sub a (word 528)) (word 528):int64=a`;
    WORD_RULE `word_add (word_sub a (word 528)) (word 432):int64=word_sub a (word 96)`] @ lengths in
  let frame = list_mk_icomb ",," [el 3 first;el 3 last] in
  let goal = mk_imp(list_mk_conj[before_guard;after_guard;geometry],
                    list_mk_comb(fst(strip_comb b),[hd first;pre;post;frame])) in
  let norm th = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th) in
  let invoke st th = MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC NOISE_WRITER_RECORD_EXEC st THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::lengths);ALL_TAC] THEN invoke "s1" before THEN invoke "s2" after THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[]));;
