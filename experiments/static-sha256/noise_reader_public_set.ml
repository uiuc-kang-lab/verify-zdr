(* Follow the record from the Noise reader's public entry through its first
   hash and its private DH adapter to the actual Snow key setter. *)
let CANDIDATE_NOISE_READER_WIRE_TO_DH_SET =
  let first=SPEC_ALL CANDIDATE_NOISE_READER_HASH_TO_DH in
  let hsp=`word_add ms (word 400):int64` in
  let set=INST
    [hsp,`sp:int64`;`0xb0ea80`,`pc:num`;`dhobj:int64`,`obj:int64`;`secret:int64`,`private:int64`;
     `word_add ms (word 656):int64`,`peer:int64`;`word_add ms (word 880):int64`,`out:int64`;
     `word(0xb06660+116):int64`,`lr:int64`;`out:int64`,`callerX19:int64`;`state:int64`,`callerX20:int64`;
     `packet:int64`,`callerX21:int64`;`adapter:int64`,`callerX22:int64`;`secret:int64`,`callerX23:int64`;
     `word_add ms (word 1088):int64`,`callerX29:int64`] (SPEC_ALL CANDIDATE_DH_ADAPTER_INSTALL_SAVED) in
  let fg,fe=dest_imp(concl first) and sg,se=dest_imp(concl set) in
  let h,a=strip_comb fe and _,b=strip_comb se in let s,entry=dest_abs(el 1 a) in
  let supplied=vsubst[s,`s:armstate`] `aligned_bytes_loaded s (word 0xb0ea80) candidate_dh_adapter_mc /\
     read(memory :> bytes256 secret) s=raw /\ read(memory :> bytes64(word_add adapter (word 16))) s=dhobj /\
     read(memory :> bytes64(word_add adapter (word 24))) s=word 0xbae3e8 /\ read(memory :> bytes64(word 0xbae418)) s=word 0xb41bd0` in
  let retained=vsubst[s,`s:armstate`] `read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state (word 32))) s=ad /\
     read(memory :> bytes256(word_add ms (word 656))) s=peer /\
     read(memory :> bytes256(word_add ms (word 688))) s=noise_handshake_public_hash ad peer /\
     read(memory :> bytes128(word_add packet (word 32))) s=tag` in
  let abi=vsubst[`word_add ms (word 528):int64`,`sp:int64`;s,`s:armstate`] noise_reader_public_slots in
  let range=`ALLPAIRS nonoverlapping [(ms:int64,1184);(shaobj,105)]
    [(word 0xb0ea80:int64,476);(secret,32);(adapter,32);(word 0xbae418,8)]` in
  let frame=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(ms,1184);memory :> bytes(shaobj,105)]` in
  let returned=rhs(concl(BETA_CONV(mk_comb(el 2 b,s)))) in
  let goal=mk_imp(list_mk_conj[fg;sg;range],list_mk_comb(h,[hd a;mk_abs(s,mk_conj(entry,supplied));
    mk_abs(s,list_mk_conj[returned;retained;abi;supplied;vsubst[s,`s:armstate`]
      `candidate_hmac_value_domain adapter shaobj s /\ aligned_bytes_loaded s (word 0xb06660) cipher_read_handshake_mc`]);frame])) in
  let rules=noise_reader_sha_images @ [AEAD_FINAL_CODE_IMAGE `candidate_dh_adapter_mc:byte list` CANDIDATE_DH_ADAPTER_EXEC;
    ALLPAIRS;ALL;C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let step name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th)) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NOISE_READER_PUBLIC_FRONT_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN step "s1" first THEN step "s2" set THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;
