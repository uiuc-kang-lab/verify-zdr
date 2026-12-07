(* Run the native HKDF before the stateful reader continuation. T1 becomes
   the new chaining key and T2 supplies the zero-nonce cipher. *)
let noise_reader_hkdf_public_exit values continuation sha_images =
  let ms=`word_add stack (word 336):int64` in
  let one=`word(FST(noise_hkdf_sha256 oldkey input)):int256` and two=`word(SND(noise_hkdf_sha256 oldkey input)):int256` in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let hash=norm(INST [ms,`ms:int64`;`adapter:int64`,`receiver:int64`;`shaobj:int64`,`obj:int64`;
                        `state:int64`,`ck:int64`;`oldkey:int256`,`k:int256`] (SPEC_ALL values)) in
  let run=norm(INST [one,`ck:int256`;two,`k:int256`;`originalX30:int64`,`lr:int64`] (SPEC_ALL continuation)) in
  let hg,he=dest_imp(concl hash) and rg,re=dest_imp(concl run) in
  let h,a=strip_comb re and _,ha=strip_comb he in let s,rb=dest_abs(el 1 a) in
  let produced=map(vsubst[s,`s:armstate`]) [`read PC s`;`read(memory :> bytes256(word_add stack (word 1520))) s`;
                                                    `read(memory :> bytes256(word_add stack (word 1440))) s`] in
  let kept=list_mk_conj(filter(fun t->not(is_eq t && mem(lhs t)produced)) (conjuncts rb)) in
  let required=rhs(concl(BETA_CONV(mk_comb(el 1 ha,s)))) in
  let geom=`ALLPAIRS nonoverlapping [(stack:int64,1712);(shaobj,105)]
     [(word 0xb06660:int64,2136);(word 0xb4153c,24);(word 0xb41e90,12);(adapter,56);(word 0xbae518,8);(word 0xbae528,8);
      (state,64);(packet,48);(obj,32);(out,33);(word 0x202d38,16);(word 0x202d48,16);
      (word 0xb41eac,1156);(word 0xb446c0,964);(word 0xb45060,292);(word 0xb451bc,8);(word 0xb45184,56);
      (word 0xb451c4,292);(word 0xb46528,20);(word 0xb43d40,264);(word 0xb44cd4,908);(word 0xb44358,872);
      (word 0xb44118,576);(word 0xb452e8,96);(word 0xb8d220,188);(word 0x2002f0,16);
      (word 0xb0ec5c,272);(word 0xb4282c,36);(word 0xb42750,220);(word 0xb42850,492);
      (word 0xb8d3b0,128);(word 0xb4787c,7880);(word 0x200600,16);(word 0x202d18,16);(word 0x202d28,16)] /\
      nonoverlapping (stack,1712) (shaobj,105)` in
  let frame=`MAYCHANGE [PC;SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(stack,1712);memory :> bytes(obj,32);memory :> bytes(shaobj,105);
                                      memory :> bytes(state,64);memory :> bytes(out,33)]` in
  let goal=mk_imp(list_mk_conj[hg;rg;geom],list_mk_comb(h,[hd a;mk_abs(s,mk_conj(required,kept));el 2 a;frame])) in
  let rules=sha_images @ [AEAD_FINAL_CODE_IMAGE `aead_noise_decrypt_mc:byte list` AEAD_NOISE_DECRYPT_EXEC;
     SNOW_MEMCPY_IMAGE;SNOW_POLY_KEY_IMAGE;SNOW_STREAM_BLOCK_IMAGE;NATIVE_CIPHER_SET_IMAGE;CIPHER_HKDF_CLEAR_IMAGE;
     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS] @ snow_reader_join_rules in
  let apply name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th)) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NOISE_READER_DH_CALLER_EXEC name THEN
     TRY(ASM_REWRITE_TAC[TRANS candidate_memcpy_mc (SYM snow_memcpy_mc)] THEN NO_TAC)] in
  let good=fst(dest_cond(snd(dest_abs(el 2 a)))) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ASM_CASES_TAC good THEN ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN apply "s1" hash THEN apply "s2" run THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;

let CANDIDATE_NOISE_READER_HKDF_SHA256_RETURN =
  noise_reader_hkdf_public_exit CANDIDATE_NOISE_READER_HKDF_SAVED_VALUES
    CANDIDATE_NOISE_READER_HKDF_AUTHENTICATED_STATE noise_reader_sha_images;;
