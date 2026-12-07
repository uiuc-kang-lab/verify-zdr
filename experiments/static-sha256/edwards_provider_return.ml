(* Specialize the detached wrapper to the exact input, output and stack
   positions at the four handshake calls. *)
let CANDIDATE_EDWARDS_PROVIDER_RETURN =
 let b=`base:int64` in let at n=edwards_select_offset b n in
 let th=INST[b,`bottom:int64`;at 4896,`seed:int64`;at 4928,`out:int64`;`scalar:int256`,`raw:int256`;
    `returnaddress:int64`,`lr:int64`](SPEC_ALL CANDIDATE_FIXED_BASE_CALLABLE) in
 let layout=SPEC b EDWARDS_PROVIDER_LAYOUT in let guard=fst(dest_imp(concl layout)) in let ctx=ASSUME guard in
 let run=MP th(CONV_RULE(DEPTH_CONV NUM_RED_CONV)(MP layout ctx)) in
 let f=rand(concl run) in let state=`\s:armstate. read SP s=word_add base (word 4864)` in
 let stable=prove(vsubst[f,`fr:armstate->armstate->bool`;state,`D:armstate->bool`]
    `!s t:armstate. D s /\ fr s t ==> D t`,BETA_TAC THEN REPEAT GEN_TAC THEN
     DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
     MP_TAC(edwards_copy_read_reg f dalek_power_abi `SP`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]) in
 let run=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable run)) in
 let h,[step;pre;post;frame]=strip_comb(concl run) in
 let point=`word(edwards_montgomery_u (dalek_field51_number(FST(SND(edwards_fixed_result_fields scalar))))
     (dalek_field51_number(FST(SND(SND(edwards_fixed_result_fields scalar)))))):int256` in
 let call=subst[`returnaddress:int64`,`word(0xb41bd0+208):int64`](vsubst[b,`ms:int64`;`noise_writer_fixed_images`,`D:armstate->bool`;
     point,`point:int256`]noise_public_fixed_base_call) in
 let extra=SPEC `s:armstate` EDWARDS_PROVIDER_IMAGES in
 GEN_ALL(prove(mk_imp(guard,call),DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
   MAP_EVERY EXISTS_TAC[pre;post] THEN BETA_TAC THEN
   CONJ_TAC THENL[X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN STRIP_ASSUME_TAC(MP extra (ASSUME `noise_writer_fixed_images s`)) THEN
     ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH];ALL_TAC] THEN
   CONJ_TAC THENL[REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
    [REWRITE_TAC(dalek_power_abi@[SOME_FLAGS;WORD_ADD_ASSOC_CONSTS;ARITH]) THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC run]));;
