(* The two HKDF digests are still in their native scratch locations. The
   installation produces the cipher key and the saved new chaining key
   required by the reader's authentication and commit paths. *)
let noise_reader_hkdf_auth auth static_rules =
  let sp=`word_add stack (word 1056):int64` in
  let inner=INST [sp,`sp:int64`;`adapter:int64`,`holder:int64`;`packet:int64`,`msg:int64`]
      (SPEC_ALL CANDIDATE_NOISE_READER_HKDF_PAIR_INSTALL) and outer=SPEC_ALL auth in
  let ig,ie=dest_imp(concl inner) and ag,ae=dest_imp(concl outer) in
  let h,a=strip_comb ae and _,ia=strip_comb ie in
  let s,b=dest_abs(el 1 a) and _,inb=dest_abs(el 1 ia) in
  let produced=map(vsubst[s,`s:armstate`])
    [`read PC s`;`read X8 s`;`read X23 s`;`read X24 s`;`read X25 s`;`read X26 s`;`read X27 s`;`read X28 s`;`read X30 s`;
     `read(memory :> bytes256 obj) s`;`read(memory :> bytes128(word_add stack (word 1216))) s`;
     `read(memory :> bytes128(word_add stack (word 1232))) s`]
    in
  let keep t=not ((is_eq t && mem (lhs t) produced) || mem(fst(strip_comb t))
      [`C_ARGUMENTS`;`noise_reader_saved_ck`]) in
  let still=list_mk_conj(filter keep (conjuncts b)) in
  let geom=`ALLPAIRS nonoverlapping [(stack:int64,1712);(obj,32)]
     [(word 0xb41eac:int64,1156);(word 0xb446c0,964);(word 0xb45060,292);(word 0xb451bc,8);(word 0xb45184,56);
      (word 0xb451c4,292);(word 0xb46528,20);(word 0xb43d40,264);(word 0xb44cd4,908);(word 0xb44358,872);
      (word 0xb44118,576);(word 0xb452e8,96);(word 0xb8d220,188);(word 0x2002f0,16)]` in
  let foot=el 3 a in
  let extra=`MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI:armstate->armstate->bool` in
  let frame=list_mk_comb(`(,,):(armstate->armstate->bool)->(armstate->armstate->bool)->armstate->armstate->bool`,[foot;extra]) in
  let goal=mk_imp(list_mk_conj[ig;ag;geom],list_mk_comb(h,[hd a;mk_abs(s,mk_conj(inb,still));el 2 a;frame])) in
  let rules=static_rules @ [AEAD_FINAL_CODE_IMAGE `aead_noise_decrypt_mc:byte list` AEAD_NOISE_DECRYPT_EXEC;
     SNOW_MEMCPY_IMAGE;SNOW_POLY_KEY_IMAGE;SNOW_STREAM_BLOCK_IMAGE;NATIVE_CIPHER_SET_IMAGE;CIPHER_HKDF_CLEAR_IMAGE;
     NOISE_READER_SAVED_CK_BYTES;NOISE_READER_WORD256;
     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS] @ snow_reader_join_rules in
  let apply name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th)) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NOISE_READER_SAVED_CK_EXEC name THEN
     TRY(ASM_REWRITE_TAC[TRANS candidate_memcpy_mc (SYM snow_memcpy_mc)] THEN NO_TAC)] in
  let _,post=dest_abs(el 2 a) in let good,_=dest_cond post in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ASM_CASES_TAC good THEN ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    apply "s1" inner THEN apply "s2" (INST [`read X25 s1:int64`,`savedX25:int64`] outer) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;

let CANDIDATE_NOISE_READER_HKDF_TAG_DECISION =
  let ckbyte off=mk_icomb(`word_zx:byte->int64`,mk_icomb(mk_icomb(`word_subword:256 word->num#num->byte`,`ck:256 word`),mk_pair(mk_small_numeral off,`8`))) in
  let cut=INST [`word_subword (ad:int256) (0,128):int128`,`lo:int128`;`word_subword (ad:int256) (128,128):int128`,`hi:int128`;
     `tag:int128`,`expected:int128`;ckbyte 240,`savedX24:int64`;ckbyte 232,`savedX26:int64`;ckbyte 248,`savedX27:int64`]
    (SPEC_ALL CANDIDATE_NOISE_READER_TAG_DECISION) in
  noise_reader_hkdf_auth cut [];;
