(* The original constructor moves the primitive pointers, calls public, and
   constructs the responder with the resulting standard chaining state. *)
let CANDIDATE_RESPONDER_ORIGINAL_FROM_FIXED_BASE_RULE =
  let at n=vsubst[mk_small_numeral n,`n:num`] `word_add ms(word n):int64` in
  let start=INST[`0xb080e0`,`pc:num`;at 5104,`sp:int64`] (SPEC_ALL CANDIDATE_RESPONDER_STACK_ADAPTER) in
  let rest=SPEC_ALL CANDIDATE_RESPONDER_PUBLIC_TO_INITIAL_STATE in
  let g,e=dest_imp(concl start) and h,f=dest_imp(concl rest) in
  let head,x=strip_comb e and _,y=strip_comb f in let s,p=dest_abs(el 1 x) in
  let before=mk_abs(s,mk_conj(p,`noise_writer_fixed_images s /\
     aligned_bytes_loaded s (word 0xb0ed6c) candidate_public_adapter_mc /\
     aligned_bytes_loaded s (word 0xb41ce0) candidate_snow_pubkey_mc /\
     read(memory :> bytes64(word 0xbae418)) s=word 0xb41bd0 /\
     read(memory :> bytes64(word 0xbae428)) s=word 0xb41ce0 /\
     read(memory :> bytes256(word 0x202d38)) s=word 0 /\
     candidate_hmac_value_domain (word_add receiver(word 8)) shaobj s /\
     read(memory :> bytes128(word 0x200400)) s=word 0x435f39313535325f4b4e5f6573696f4e /\
     read(memory :> bytes128(word 0x2006a0)) s=word 0x3635324148535f796c6f506168436168 /\
     read(memory :> bytes256 private) s=raw /\ read(memory :> bytes256 binding) s=bind`)) in
  let frame=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(ms,5648);memory :> bytes(obj,64);memory :> bytes(shaobj,105);
               memory :> bytes(out,401);memory :> bytes(word_add receiver(word 8),8)]` in
  let areas=`[(ms:int64,5648);(receiver,64);(obj,64);(shaobj,105);(out,401)]` in
  let other=`[(word 0xb080e0:int64,668);(word 0xb0ed6c,312);(word 0xb41ce0,12);
    (word 0xbae418,8);(word 0xbae428,8);(word 0x202d38,32);(private,32);(binding,32);
    (word 0x200400,16);(word 0x2006a0,16);(word 0xb0ec5c,272);(word 0xb4282c,36);
    (word 0xb42750,220);(word 0xb42850,492);(word 0xb8d220,188);(word 0xb8d3b0,128);
    (word 0xb4787c,7880);(word 0x200600,16);(word 0x202d18,16);(word 0x202d28,16)]` in
  let layout=mk_conj(dalek_region_layout areas noise_writer_fixed_regions,dalek_region_layout areas other) in
  let sizes=map fst[CANDIDATE_BUILD_RESPONDER_EXEC;CANDIDATE_PUBLIC_ADAPTER_EXEC;CANDIDATE_SNOW_PUBKEY_EXEC;
    CANDIDATE_SNOW_SET_EXEC;CANDIDATE_HASH_EXEC;SHA256_RESET_EXEC;SHA_INPUT_PREFIX_EXEC;SHA_RESULT_EXEC;
    CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;CANDIDATE_COMPRESS_EXEC] in
  let rules=[noise_writer_fixed_images;HASH_SHORT_STATIC_CODE;SHA_STREAM_CODE_IMAGE;C_ARGUMENTS;ALL;ALLPAIRS;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;
    SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]@sizes in
  let norm th=CONV_RULE(DEPTH_CONV NUM_RED_CONV)(REWRITE_RULE rules th) in
  let step i th=MP_TAC(norm th) THEN ARM_BIGSTEP_TAC CANDIDATE_BUILD_RESPONDER_EXEC i THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  let target=list_mk_comb(head,[hd x;before;el 2 y;frame]) in
  let combined=prove(itlist(fun a b->mk_imp(a,b))[e;f;layout]target,DISCH_TAC THEN DISCH_TAC THEN
    REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb080e0) candidate_build_responder_mc` ASSUME_TAC THENL
      [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::sizes);ALL_TAC] THEN
    step "s1" (ASSUME e) THEN step "s2" (ASSUME f) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]) in
  let guard=list_mk_conj[g;h;layout] in
  let a,b=CONJ_PAIR(ASSUME guard) in let b,c=CONJ_PAIR b in
  GEN_ALL(DISCH guard(MP(MP(MP combined(MP start a))(MP rest b))c));;
