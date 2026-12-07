(* Compose the two concrete public-key setter invocations with both SHA
   calls and the constructor's final state stores, from public-adapter entry. *)
let CANDIDATE_RESPONDER_PUBLIC_TO_INITIAL_STATE =
  let at n=vsubst[mk_small_numeral n,`n:num`] `word_add ms (word n):int64` in
  let key=`word(x25519_rfc7748_value raw (word 9)):int256` in
  let public=INST[at 5112,`adapter:int64`;at 5392,`out:int64`;at 5584,`fp:int64`;
    `word(0xb080e0+84):int64`,`lr:int64`;`out:int64`,`r19:int64`;`binding:int64`,`r20:int64`;
    `private:int64`,`r21:int64`;at 5168,`r22:int64`] (SPEC_ALL CANDIDATE_PUBLIC_ADAPTER_FROM_FIXED_BASE_RULE) in
  let hashes=INST[at 4576,`ms:int64`;`shaobj:int64`,`obj:int64`;`raw:int256`,`sk:int256`;key,`pub:int256`]
    (SPEC_ALL CANDIDATE_RESPONDER_INITIAL_STATE) in
  let g1,e=dest_imp(concl public) and g2,f=dest_imp(concl hashes) in
  let head,x=strip_comb e and _,y=strip_comb f in let s,p=dest_abs(el 1 x) in
  let pre=mk_abs(s,mk_conj(p,`aligned_bytes_loaded s (word 0xb080e0) candidate_build_responder_mc /\
    candidate_hmac_value_domain (word_add ms(word 5112)) shaobj s /\
    read(memory :> bytes128(word 0x200400)) s=word 0x435f39313535325f4b4e5f6573696f4e /\
    read(memory :> bytes128(word 0x2006a0)) s=word 0x3635324148535f796c6f506168436168 /\
    read(memory :> bytes256 binding) s=bind /\ read(memory :> bytes64(word_add ms(word 5592))) s=lr`)) in
  let frame=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(ms,5648);memory :> bytes(obj,64);memory :> bytes(shaobj,105);memory :> bytes(out,401)]` in
  let geom=`ALLPAIRS nonoverlapping [(ms:int64,5648);(obj,64);(shaobj,105);(out,401)]
    [(word 0xb080e0,668);(word 0xb0ed6c,312);(private,32);(binding,32);
     (word 0x200400,16);(word 0x2006a0,16);(word 0xb0ec5c,272);(word 0xb4282c,36);
     (word 0xb42750,220);(word 0xb42850,492);(word 0xb8d220,188);(word 0xb8d3b0,128);
     (word 0xb4787c,7880);(word 0x200600,16);(word 0x202d18,16);(word 0x202d28,16)] /\
     nonoverlapping(ms,5648)(obj,64)` in
  let lengths=map fst[CANDIDATE_BUILD_RESPONDER_EXEC;CANDIDATE_PUBLIC_ADAPTER_EXEC;CANDIDATE_HASH_EXEC;
    SHA256_RESET_EXEC;SHA_INPUT_PREFIX_EXEC;SHA_RESULT_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;CANDIDATE_COMPRESS_EXEC] in
  let rules=[C_ARGUMENTS;HASH_SHORT_STATIC_CODE;SHA_STREAM_CODE_IMAGE;ALL;ALLPAIRS;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;
    SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] @ lengths in
  let norm th=CONV_RULE(DEPTH_CONV NUM_RED_CONV)(REWRITE_RULE rules th) in
  let first=ASSUME e and final=ASSUME f in
  let step i th=MP_TAC(norm th) THEN ARM_BIGSTEP_TAC CANDIDATE_BUILD_RESPONDER_EXEC i THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  let combined=prove(itlist (fun a b->mk_imp(a,b)) [e;f;geom](list_mk_comb(head,[hd x;pre;el 2 y;frame])),DISCH_TAC THEN DISCH_TAC THEN
   REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb080e0) candidate_build_responder_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::lengths);ALL_TAC] THEN step "s1" first THEN step "s2" final THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]) in
  let guard=list_mk_conj[g1;g2;geom] in let a,rest=CONJ_PAIR(ASSUME guard) in let b,c=CONJ_PAIR rest in
  GEN_ALL(DISCH guard(MP (MP (MP combined (MP public a)) (MP hashes b)) c));;
