(* Starting immediately after both native HKDF digests are available, keep the
   first as the new chaining key and install the second in the Snow cipher. *)
let CANDIDATE_NOISE_READER_HKDF_PAIR_INSTALL =
  let half n=mk_icomb(mk_icomb(`word_subword:256 word->num#num->int128`,`k:256 word`),mk_pair(mk_small_numeral n,`128`)) in
  let pc=`0xb06660` in
  let ready=INST [pc,`pc:num`] (SPEC_ALL CANDIDATE_NOISE_READER_HKDF_BOTH_VALUES) in
  let install=INST [pc,`pc:num`;half 0,`lo:int128`;half 128,`hi:int128`] (SPEC_ALL CANDIDATE_NOISE_READER_KEY_HANDOFF_INPUTS) in
  let hg,_=dest_imp(concl ready) and ig,ens=dest_imp(concl install) in let h,a=strip_comb ens in
  let s,b=dest_abs(el 1 a) in
  let ignored=[`read X1 s`;`read(memory :> bytes128(word_add sp (word 384))) s`;`read(memory :> bytes128(word_add sp (word 400))) s`] in
  let filtered=list_mk_conj(filter(fun t->not(is_eq t && mem(lhs t)(map(vsubst[s,`s:armstate`])ignored))) (conjuncts b)) in
  let before=subst [`word(0xb06660+308):int64`,`word(0xb06660+460):int64`;
                    `word_add sp (word 464):int64`,`word_add sp (word 352):int64`] filtered in
  let pre=mk_conj(before,vsubst[s,`s:armstate`] `aligned_bytes_loaded s (word 0xb4153c) clear_bytes_mc /\
                                                   read(memory :> bytes256(word_add sp (word 384))) s=k`) in
  let _,p=dest_abs(el 2 a) in
  let post=mk_conj(p,vsubst[s,`s:armstate`] `read(memory :> bytes256 obj) s=k`) in
  let frame=`MAYCHANGE [X18;X23;X24;X25;X26;X27;X28;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(word_add sp (word 12),116);memory :> bytes(word_add sp (word 228),121);
               memory :> bytes(word_add sp (word 352),32);memory :> bytes(word_add sp (word 424),32);
               memory :> bytes(word_add sp (word 460),1);memory :> bytes(word_add sp (word 496),33);memory :> bytes(obj,32)]` in
  let g=mk_imp(mk_conj(hg,ig),list_mk_comb(h,[hd a;mk_abs(s,pre);mk_abs(s,post);frame])) in
  let rules=[CIPHER_HKDF_CLEAR_IMAGE;NATIVE_CIPHER_SET_IMAGE;ALLPAIRS;ALL;C_ARGUMENTS;NOISE_READER_WORD256;
             MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
             GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let apply name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ARM_BIGSTEP_TAC NOISE_READER_SAVED_CK_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(g,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    apply "s1" ready THEN apply "s2" install THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;
