(* From the public reader entry to its private adapter return. The 32 returned
   bytes are the little-endian RFC 7748 coordinate of the original inputs. *)
let CANDIDATE_NOISE_READER_SHARED_SECRET =
  let first=SPEC_ALL CANDIDATE_NOISE_READER_PRIVATE_POINT_RETURN in
  let last=INST[`word_add ms (word 5248):int64`,`peerbuf:int64`;`word_add ms (word 5472):int64`,`tagged:int64`;
    `dalek_clamped_scalar raw`,`seedvalue:int256`;`peer:int256`,`raw:int256`;
    `word(x25519_rfc7748_value (word 0) (word 9)):int256`,`point:int256`;
    `word(0xb06660+116):int64`,`lr:int64`;`out:int64`,`callerX19:int64`;`state:int64`,`callerX20:int64`;
    `packet:int64`,`callerX21:int64`;`adapter:int64`,`callerX22:int64`;`private:int64`,`callerX23:int64`;
    `word_add ms (word 5680):int64`,`callerX29:int64`] (SPEC_ALL CANDIDATE_DH_ADAPTER_RFC7748_SOME_RETURN) in
  let g1,e=dest_imp(concl first) and g2,f=dest_imp(concl last) in
  let h,a=strip_comb e and _,b=strip_comb f in let s,p=dest_abs(el 1 a) and _,q=dest_abs(el 2 b) in
  let pre=mk_abs(s,mk_conj(p,`noise_snow_dalek_domain s /\ read(memory :> bytes256(word 0x202d38)) s=word 0 /\
      read(memory :> bytes128(word 0x2006f0)) s=noise_dh_mask`)) in
  let slots=vsubst[`word_add ms (word 5120):int64`,`sp:int64`]noise_reader_public_slots in
  let extra=`aligned_bytes_loaded s (word 0xb06660) cipher_read_handshake_mc /\
    read(memory :> bytes128(word 0x2006f0)) s=noise_dh_mask /\
    read(memory :> bytes256(word_add ms (word 5473))) s=word(x25519_rfc7748_value raw peer) /\
    read(memory :> bytes256 state) s=oldkey /\ read(memory :> bytes256(word_add state (word 32))) s=prior /\
    read(memory :> bytes256(word_add ms (word 5248))) s=peer /\
    read(memory :> bytes256(word_add ms (word 5280))) s=noise_handshake_public_hash prior peer /\
    read(memory :> bytes128(word_add packet (word 32))) s=tag` in
  let post=mk_abs(s,list_mk_conj[q;extra;slots]) in
  let areas=`[(ms:int64,5776);(obj,64);(shaobj,105)]` in
  let layout=dalek_region_layout areas noise_snow_regions in
  let misc=`ALLPAIRS nonoverlapping [(ms:int64,5776);(obj,64);(shaobj,105)]
    [(word 0xb06660,2136);(word 0xb0ea80,476);(word 0x202d38,32);(word 0x2006f0,16);(state,64);(packet,48)] /\
    nonoverlapping (ms,5776)(obj,64)` in
  let defs=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let coarse=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(ms,5776);memory :> bytes(obj,64);memory :> bytes(shaobj,105)]` in
  let frame=list_mk_icomb ",," [coarse;el 3 b] in
  let guard=list_mk_conj[g1;g2;layout;misc] in
  let goal=mk_imp(guard,list_mk_comb(h,[hd a;pre;post;frame])) in
  let wider=prove(list_mk_icomb "subsumed" [el 3 a;coarse],REWRITE_TAC(defs @ [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SUBSUMED_MAYCHANGE_TAC) in
  let stable=SPEC_ALL(noise_snow_domain_stable coarse defs areas) in
  let images=map noise_snow_image_read[candidate_dh_adapter_mc;candidate_snow_set_mc;candidate_memcpy_mc;cipher_read_handshake_mc] in
  let rules=images @ defs @ [NOISE_DH_RFC7748_RECLAMP;NOISE_DH_LANES;noise_writer_fixed_images;ALL;ALLPAIRS;C_ARGUMENTS;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let stage label th=MP_TAC(norm th) THEN ARM_BIGSTEP_TAC NOISE_READER_PUBLIC_FRONT_EXEC label THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  let a1,gs=CONJ_PAIR(ASSUME guard) in let a2,gs=CONJ_PAIR gs in let ro,extra=CONJ_PAIR gs in
  let prefix=MATCH_MP ENSURES_FRAME_SUBSUMED(CONJ wider(MP first a1)) in
  let both=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP stable ro)prefix)) in
  GEN_ALL(prove(goal,DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    MP_TAC(norm extra) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06660) cipher_read_handshake_mc` ASSUME_TAC THENL
      [ASM_REWRITE_TAC images;ALL_TAC] THEN stage "s1" both THEN stage "s2" (MP last a2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
