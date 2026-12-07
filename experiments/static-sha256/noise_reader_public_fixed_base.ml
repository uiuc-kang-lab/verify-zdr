(* The Snow setter copies the adapter's clamped key and dispatches to linked
   fixed-base multiplication. Both outer save areas and the transcript remain
   live while that routine runs. *)
let CANDIDATE_NOISE_READER_WIRE_TO_FIXED_BASE =
  let first=SPEC_ALL CANDIDATE_NOISE_READER_WIRE_TO_DH_SET in
  let snow=INST
    [`word_add ms (word 272):int64`,`sp:int64`;`dhobj:int64`,`obj:int64`;`word_add ms (word 400):int64`,`src:int64`;
     `dalek_clamped_scalar raw`,`raw:int256`;`word_add ms (word 464):int64`,`fp:int64`;
     `word(0xb0ea80+100):int64`,`lr:int64`;`word_add ms (word 880):int64`,`r19:int64`]
    (SPEC_ALL CANDIDATE_SNOW_SET_TO_FIXED_BASE) in
  let fg,fe=dest_imp(concl first) and sg,se=dest_imp(concl snow) in
  let h,a=strip_comb fe and _,b=strip_comb se in let s,entry=dest_abs(el 1 a) in
  let load=vsubst[s,`s:armstate`] `aligned_bytes_loaded s (word 0xb41bd0) candidate_snow_set_mc` in
  let geometry=`ALLPAIRS nonoverlapping [(ms:int64,1184);(shaobj,105);(dhobj,64)] [(word 0xb41bd0:int64,256)] /\
     ALLPAIRS nonoverlapping [(dhobj,64)] [(ms,1184);(shaobj,105);(secret,32);(adapter,56);(state,64);(packet,48);
       (word 0xb06660,2136);(word 0xb0ea80,476);(word 0xbae418,8);(word 0xb0ec5c,272);(word 0xb4282c,36);
       (word 0xb42750,220);(word 0xb42850,492);(word 0xb8d220,188);(word 0xb8d3b0,128);(word 0xb4787c,7880);
       (word 0x200600,16);(word 0x202d18,16);(word 0x202d28,16)]` in
  let at_end th=rhs(concl(BETA_CONV(mk_comb(th,s)))) in
  let overwritten t=is_eq t && mem(lhs t)(map (vsubst[s,`s:armstate`]) [`read PC s`;`read SP s`;`read X19 s`;`read X29 s`;`read X30 s`]) in
  let keep=filter(fun t -> not(overwritten t || fst(strip_comb t)=`C_ARGUMENTS`)) (conjuncts(at_end(el 2 a))) in
  let frame=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(ms,1184);memory :> bytes(shaobj,105);memory :> bytes(dhobj,32)]` in
  let goal=mk_imp(list_mk_conj[fg;sg;geometry],list_mk_comb(h,[hd a;mk_abs(s,mk_conj(entry,load));
    mk_abs(s,list_mk_conj(at_end(el 2 b)::load::keep));frame])) in
  let rules=noise_reader_sha_images @ [AEAD_FINAL_CODE_IMAGE `candidate_dh_adapter_mc:byte list` CANDIDATE_DH_ADAPTER_EXEC;
    AEAD_FINAL_CODE_IMAGE `cipher_read_handshake_mc:byte list` NOISE_READER_PUBLIC_FRONT_EXEC;
    ALLPAIRS;ALL;C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let step name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th)) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC CANDIDATE_SNOW_SET_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN step "s1" first THEN step "s2" snow THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;
