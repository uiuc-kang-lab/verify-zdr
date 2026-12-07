(* From the first setter's real return, compute the RFC 7748 contribution,
   erase the adapter temporaries and retire the receiver before returning
   Some(shared) to either Noise caller. *)
let CANDIDATE_DH_ADAPTER_RFC7748_SOME_RETURN =
  let first=INST[`word_add ms (word 3216):int64`,`work:int64`]
    (SPEC_ALL CANDIDATE_DH_ADAPTER_RFC7748_CONTRIBUTION) in
  let last=INST[`word_add ms (word 5056):int64`,`fp:int64`;`tagged:int64`,`out:int64`;
    `word(x25519_rfc7748_value seedvalue raw):int256`,`shared:int256`] (SPEC_ALL CANDIDATE_DH_ADAPTER_RESET_SOME_LINKED_IMAGES) in
  let g1,e=dest_imp(concl first) and g2,f=dest_imp(concl last) in
  let h,a=strip_comb e and _,b=strip_comb f in let s,p=dest_abs(el 1 a) in
  let pre=mk_abs(s,mk_conj(p,`noise_writer_fixed_images s /\ read(memory :> bytes256(word 0x202d38)) s=word 0`)) in
  let areas=`[(word_add ms (word 3216):int64,1776);(word_add ms (word 5024),32)]` in
  let layout=dalek_region_layout areas (mk_list(dest_list noise_writer_fixed_regions @
    dest_list `[(word 0xb0ea80:int64,476);(word 0x202d38,32)]`,`:int64#num`)) in
  let frame=list_mk_icomb ",," [el 3 a;el 3 b] in
  let goal=mk_imp(list_mk_conj[g1;g2;layout],list_mk_comb(h,[hd a;pre;el 2 b;frame])) in
  let code=map noise_snow_image_read [candidate_dh_adapter_mc;candidate_snow_set_mc;candidate_memcpy_mc] in
  let rules=code @ [noise_writer_fixed_images;NOISE_DH_LANES;C_ARGUMENTS;ALL;ALLPAIRS;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;
    SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let invoke name th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC CANDIDATE_DH_ADAPTER_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb0ea80) candidate_dh_adapter_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC code;ALL_TAC] THEN invoke "s1" first THEN invoke "s2" last THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
