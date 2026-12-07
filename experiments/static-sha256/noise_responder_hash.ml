(* The responder calls its linked SHA adapter with the fixed protocol name
   and 32 binding bytes, then with that digest and the 32-byte public key. *)
let CANDIDATE_RESPONDER_INITIAL_HASHES =
  let pc = `0xb080e0` and at n = vsubst[mk_small_numeral n,`n:num`] `word_add ms (word n):int64` in
  let protocol = `noise_nk_protocol_name:int256` and bind = `bind:int256` and pub = `pub:int256` in
  let interim = `noise_handshake_public_hash noise_nk_protocol_name bind` in
  let call left right out a b lr = SPECL[`ms:int64`;at 536;`obj:int64`;at out;left;right;a;b;lr]
    CANDIDATE_HASH_32_32_WORDS in
  let name=SPECL[pc;at 528;`binding:int64`] CANDIDATE_RESPONDER_NAME_HASH_CALL
  and first=call (at 976) `binding:int64` 912 protocol bind `word(0xb080e0+136):int64`
  and between=SPECL[pc;at 528] CANDIDATE_RESPONDER_PUBLIC_HASH_CALL
  and second=call (at 912) (at 816) 880 interim pub `word(0xb080e0+168):int64` in
  let limits=map fst[CANDIDATE_BUILD_RESPONDER_EXEC;CANDIDATE_HASH_EXEC;SHA256_RESET_EXEC;SHA_INPUT_PREFIX_EXEC;
      SHA_RESULT_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;CANDIDATE_COMPRESS_EXEC] in
  let rules=[C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;HASH_SHORT_STATIC_CODE;SHA_STREAM_CODE_IMAGE;ALL;ALLPAIRS;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] @ limits in
  let norm th=CONV_RULE(DEPTH_CONV NUM_RED_CONV)(REWRITE_RULE rules th) in
  let (_,params)=strip_comb(snd(dest_imp(concl name))) in
  let (s,p)=dest_abs(el 1 params) in
  let before=mk_abs(s,mk_conj(p,`candidate_hmac_value_domain (word_add ms(word 536)) obj s /\
    read X19 s=out /\ read X21 s=private /\
    read(memory :> bytes256 private) s=sk /\ read(memory :> bytes256 binding) s=bind /\
    read(memory :> bytes256(word_add ms(word 816))) s=pub /\
    read(memory :> bytes64(word_add ms(word 1016))) s=lr`)) in
  let after=`\s:armstate. aligned_bytes_loaded s (word 0xb080e0) candidate_build_responder_mc /\
    read PC s=word(0xb080e0+168) /\ read SP s=word_add ms(word 528) /\
    read X29 s=word_add ms(word 1008) /\ read X22 s=word_add ms(word 592) /\
    read X19 s=out /\ read X20 s=binding /\ read X21 s=private /\
    read(memory :> bytes256 private) s=sk /\ read(memory :> bytes256 binding) s=bind /\
    read(memory :> bytes256(word_add ms(word 816))) s=pub /\
    read(memory :> bytes256(word_add ms(word 848))) s=noise_nk_protocol_name /\
    read(memory :> bytes256(word_add ms(word 880))) s=
      noise_handshake_public_hash (noise_handshake_public_hash noise_nk_protocol_name bind) pub /\
    read(memory :> bytes64(word_add ms(word 1016))) s=lr` in
  let frame=`MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(ms,528);memory :> bytes(obj,105);memory :> bytes(word_add ms(word 848),96);
               memory :> bytes(word_add ms(word 976),32)]` in
  let layout=`aligned 16 (ms:int64) /\ nonoverlapping(ms,1072)(obj,105) /\
    ALLPAIRS nonoverlapping [(ms,1072);(obj,105)] [(word 0xb080e0,668);(private,32);(binding,32)] /\
    ALLPAIRS nonoverlapping [(word_add ms(word 848),32);(word_add ms(word 976),32)]
      [(word 0xb0ec5c,272);(word 0xb4282c,36);(word 0xb42750,220);(word 0xb42850,492);
       (word 0xb8d220,188);(word 0xb8d3b0,128);(word 0xb4787c,7880);
       (word 0x200600,16);(word 0x202d18,16);(word 0x202d28,16)]` in
  let guard= list_mk_conj[layout;fst(dest_imp(concl name));fst(dest_imp(concl first));fst(dest_imp(concl second))] in
  let invoke (i,th)=let rule=norm th in MP_TAC rule THEN
    (if is_imp(concl rule) then ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
       ALL_TAC] else ALL_TAC) THEN
    ARM_BIGSTEP_TAC CANDIDATE_BUILD_RESPONDER_EXEC ("s"^string_of_int i) THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(fst(strip_comb(snd(dest_imp(concl name)))),
    [`arm`;before;after;frame])),REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb080e0) candidate_build_responder_mc` ASSUME_TAC THENL
      [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::limits);ALL_TAC] THEN
    MAP_EVERY invoke (zip(1--4)[name;first;between;second]) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
