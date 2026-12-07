(* The public cipher and native transcript hash execute in successive nested
   frames of the same Noise caller. Rejection returns its original state. *)
let noise_reader_complete_auth hash_return static_domain domain_rules =
  let sp=`word_add stack (word 1056):int64` and projection n =
    mk_icomb(mk_icomb(`word_subword:256 word->num#num->int128`,`ad:int256`),mk_pair(mk_small_numeral n,`128`)) in
  let lo=projection 0 and hi=projection 128 in
  let accepted=list_mk_comb(`snow_handshake_tag:int256->int64->int128->int128->int128`,[`k:int256`;`word 0:int64`;lo;hi]) in
  let accepted=mk_eq(accepted,`tag:int128`) in
  let ckbyte off=mk_icomb(`word_zx:byte->int64`,mk_icomb(mk_icomb(`word_subword:256 word->num#num->byte`,`ck:256 word`),mk_pair(mk_small_numeral off,`8`))) in
  let snow=INST [lo,`lo:int128`;hi,`hi:int128`;`tag:int128`,`expected:int128`;
                 ckbyte 240,`savedX24:int64`;ckbyte 232,`savedX26:int64`;ckbyte 248,`savedX27:int64`]
    (SPEC_ALL CANDIDATE_NOISE_READER_SNOW_CIPHER) in
  let gate=INST [sp,`sp:int64`;accepted,`ok:bool`] (SPEC_ALL CANDIDATE_NOISE_READER_AUTH_RETIRE)
  and error=INST [sp,`sp:int64`] (SPEC_ALL CANDIDATE_NOISE_READER_AUTH_REJECT_RETURN) in
  let hash=INST [`word_add stack (word 528):int64`,`ms:int64`;`out:int64`,`option:int64`] (SPEC_ALL hash_return) in
  let sg,se=dest_imp(concl snow) and hg,he=dest_imp(concl hash) and _,ee=dest_imp(concl error) in
  let h,a=strip_comb se in let s,b=dest_abs(el 1 a) in
  let layout,_=dest_imp(concl(SPEC_ALL CANDIDATE_NOISE_READER_TAG_DECISION)) in
  let _,geom=dest_conj layout in
  let hashregions=`ALLPAIRS nonoverlapping [(stack:int64,1712);(obj,32);(out,33)]
      [(word 0xb0ec5c:int64,272);(word 0xb4282c,36);(word 0xb42750,220);(word 0xb42850,492);(word 0xb8d220,188);
       (word 0xb8d3b0,128);(word 0xb4787c,7880);(word 0x200600,16);(word 0x202d18,16);(word 0x202d28,16);
       (word_add adapter (word 32),8);(shaobj,105)] /\ nonoverlapping (shaobj,105) (out,33)` in
  let extra=vsubst[s,`s:armstate`;sp,`sp:int64`] `
   aligned_bytes_loaded s (word 0xb06660) cipher_read_handshake_mc /\ aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\
   read (memory :> bytes128(word 0x202d38)) s = word 0 /\ read (memory :> bytes128(word 0x202d48)) s = word 0 /\
   read (memory :> bytes64(word_add sp (word 568))) s = lr /\ read (memory :> bytes(state,64)) s = oldstate /\
   read (memory :> bytes256(word_add sp (word 128))) s = peer /\ noise_reader_saved_ck ck sp s` in
  let domain=mk_comb(static_domain,s) in
  let post q=rhs(concl(BETA_CONV(mk_comb(el 2(snd(strip_comb q)),s)))) in
  let good=mk_conj(post he,vsubst[s,`s:armstate`] `read(memory :> bytes256 obj) s = word 0`) in
  let frame=`MAYCHANGE [PC;SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(stack,1712);memory :> bytes(obj,32);memory :> bytes(shaobj,105);
                                        memory :> bytes(state,64);memory :> bytes(out,33)]` in
  let goal=mk_imp(list_mk_conj[sg;geom;hg;hashregions],list_mk_comb(h,[hd a;mk_abs(s,list_mk_conj[b;extra;domain]);
                                                      mk_abs(s,mk_cond(accepted,good,post ee));frame])) in
  let rules=domain_rules @ [snow_decrypt_layout;ALLPAIRS;ALL;C_ARGUMENTS;NATIVE_CIPHER_SET_IMAGE;
      MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;
      NOISE_READER_SAVED_CK_BYTES;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let apply name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NOISE_READER_AUTH_STATUS_EXEC name THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    SUBGOAL_THEN `!s. read(memory :> bytes256(word_add stack (word 1216))) s = ad <=>
      read(memory :> bytes128(word_add stack (word 1216))) s = word_subword ad (0,128) /\
      read(memory :> bytes128(word_add stack (word 1232))) s = word_subword ad (128,128)` ASSUME_TAC THENL
       [REWRITE_TAC[NOISE_READER_WORD256;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
    ASM_CASES_TAC accepted THEN ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN apply "s1" snow THENL
      [apply "s2" gate THEN apply "s3" hash;apply "s2" error] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;

let noise_reader_sha_images =
  HASH_SHORT_STATIC_CODE :: map (fun (image,exec) -> AEAD_FINAL_CODE_IMAGE image exec)
      [(`candidate_hash_mc:byte list`,CANDIDATE_HASH_EXEC);(`sha256_reset_mc:byte list`,SHA256_RESET_EXEC);
       (`sha_input_mc:byte list`,SHA_INPUT_PREFIX_EXEC);(`sha_result_mc:byte list`,SHA_RESULT_EXEC);
       (`candidate_memcpy_mc:byte list`,CANDIDATE_MEMCPY_EXEC);(`candidate_memset_mc:byte list`,CANDIDATE_MEMSET_EXEC);
       (`candidate_compress_mc:byte list`,CANDIDATE_COMPRESS_EXEC)];;

let CANDIDATE_NOISE_READER_AUTHENTICATED_STATE =
  noise_reader_complete_auth CANDIDATE_NOISE_READER_HASH_COMMIT_WORDS
    `\s. candidate_hmac_value_domain adapter shaobj s`
    noise_reader_sha_images;;
