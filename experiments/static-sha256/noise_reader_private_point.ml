(* The reader's first native SHA and private setter return to adapter +100.
   The original reader and nested adapter save areas survive key installation. *)
let CANDIDATE_NOISE_READER_PRIVATE_POINT_RETURN =
  let first=INST[`word_add ms (word 4592):int64`,`ms:int64`;`obj:int64`,`dhobj:int64`;
    `private:int64`,`secret:int64`;`oldkey:int256`,`ck:int256`;`prior:int256`,`ad:int256`]
    (SPEC_ALL CANDIDATE_NOISE_READER_WIRE_TO_DH_SET) in
  let physical=noise_bind_fixed_images `[(ms:int64,4992);(obj,64)]` 2 CANDIDATE_SNOW_SET_FROM_FIXED_BASE in
  let set=INST[`word_add ms (word 4992):int64`,`src:int64`;`dalek_clamped_scalar raw`,`scalar:int256`;
    `word(0xb0ea80+100):int64`,`ret:int64`;`word(x25519_rfc7748_value raw (word 9)):int256`,`point:int256`] (SPEC_ALL physical) in
  let g1,e=dest_imp(concl first) and g2,_=dest_imp(concl set) in let h,a=strip_comb e in
  let s,p=dest_abs(el 1 a) and asp=`word_add ms (word 4992):int64` in
  let static=`noise_writer_fixed_images s /\ read(memory :> bytes64(word 0xbae438)) s=word 0xb41b34` in
  let adapter=vsubst[asp,`sp:int64`;`word(0xb06660+116):int64`,`lr:int64`;`out:int64`,`callerX19:int64`;
    `state:int64`,`callerX20:int64`;`packet:int64`,`callerX21:int64`;`adapter:int64`,`callerX22:int64`;
    `private:int64`,`callerX23:int64`;`word_add ms (word 5680):int64`,`callerX29:int64`] noise_dh_adapter_slots in
  let outer=vsubst[`word_add ms (word 5120):int64`,`sp:int64`]noise_reader_public_slots in
  let values=`aligned_bytes_loaded s (word 0xb06660) cipher_read_handshake_mc /\
    aligned_bytes_loaded s (word 0xb0ea80) candidate_dh_adapter_mc /\ read PC s=word(0xb0ea80+100) /\
    read SP s=word_add ms (word 4992) /\ read X19 s=word_add ms (word 5472) /\
    read X20 s=word_add ms (word 5248) /\ read X21 s=obj /\ read X22 s=word 0xbae3e8 /\
    read X23 s=word 0xb41bd0 /\ read X29 s=word_add ms (word 5056) /\
    read(memory :> bytes256 obj) s=dalek_clamped_scalar raw /\
    read(memory :> bytes256(word_add obj (word 32))) s=word(x25519_rfc7748_value raw (word 9)) /\
    read(memory :> bytes256 state) s=oldkey /\ read(memory :> bytes256(word_add state (word 32))) s=prior /\
    read(memory :> bytes256(word_add ms (word 5248))) s=peer /\
    read(memory :> bytes256(word_add ms (word 5280))) s=noise_handshake_public_hash prior peer /\
    read(memory :> bytes128(word_add packet (word 32))) s=tag` in
  let writes=`[(ms:int64,5776);(obj,64);(shaobj,105)]` in
  let layout=dalek_region_layout writes (mk_list(dest_list noise_writer_fixed_regions @
    dest_list `[(word 0xb0ea80:int64,476);(word 0xb06660,2136);(word 0xbae438,8);(state,64);(packet,48)]`,`:int64#num`)) in
  let frame=list_mk_icomb ",," [el 3 a;rand(snd(dest_imp(concl set)))] in
  let post=mk_abs(s,list_mk_conj[static;adapter;outer;values]) in
  let goal=mk_imp(list_mk_conj[g1;g2;layout;`nonoverlapping(ms:int64,5776)(obj,64)`],
    list_mk_comb(h,[hd a;mk_abs(s,mk_conj(p,static));post;frame])) in
  let images=map noise_snow_image_read[candidate_snow_set_mc;candidate_memcpy_mc;candidate_dh_adapter_mc;cipher_read_handshake_mc] in
  let rules=images @ [noise_writer_fixed_images;ALL;ALLPAIRS;C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
    MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let invoke label th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC NOISE_READER_PUBLIC_FRONT_EXEC label THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06660) cipher_read_handshake_mc` ASSUME_TAC THENL
      [ASM_REWRITE_TAC images;ALL_TAC] THEN invoke "s1" first THEN invoke "s2" set THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
