(* Both calls made below the public adapter and both calls below the private
   adapter use their respective linked fixed-base entries. The variable-base
   contribution itself is the native RFC 7748 execution for these inputs. *)
let CANDIDATE_NOISE_WRITER_SHARED_SECRET =
  let first=SPEC_ALL CANDIDATE_NOISE_WRITER_PRIVATE_POINT_RETURN in
  let last=INST[`peer:int64`,`peerbuf:int64`;`word_add ms (word 5280):int64`,`tagged:int64`;
    `dalek_clamped_scalar raw`,`seedvalue:int256`;`peerkey:int256`,`raw:int256`;`retired:int256`,`point:int256`;
    `word(0xb06eb8+112):int64`,`lr:int64`;`state:int64`,`callerX19:int64`;`dst:int64`,`callerX20:int64`;
    `adapter:int64`,`callerX21:int64`;`peer:int64`,`callerX22:int64`;`private:int64`,`callerX23:int64`;
    `word_add ms (word 5424):int64`,`callerX29:int64`] (SPEC_ALL CANDIDATE_DH_ADAPTER_RFC7748_SOME_RETURN) in
  let g1,e=dest_imp(concl first) and g2,f=dest_imp(concl last) in
  let h,a=strip_comb e and _,b=strip_comb f in let s,p=dest_abs(el 1 a) and _,q=dest_abs(el 2 b) in
  let pre=mk_abs(s,mk_conj(p,`noise_snow_dalek_domain s`)) in
  let post=mk_abs(s,mk_conj(q,`read(memory :> bytes256(word_add ms (word 5281))) s=
      word(x25519_rfc7748_value raw peerkey) /\
    read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state (word 32))) s=prior /\
    read(memory :> bytes256(word_add ms (word 5120))) s=pub /\
    read(memory :> bytes256(word_add ms (word 5152))) s=noise_handshake_public_hash prior pub /\
    read(memory :> bytes64(word_add ms (word 5432))) s=lr`)) in
  let areas=`[(ms:int64,5520);(obj,64);(shaobj,105)]` in
  let layout=dalek_region_layout areas noise_snow_regions in
  let misc=`ALLPAIRS nonoverlapping [(ms:int64,5520);(obj,64);(shaobj,105)]
    [(word 0xb06eb8,1364);(word 0xb0ea80,476);(word 0x202d38,32);(state,64)] /\
    nonoverlapping (ms,5520)(obj,64)` in
  let defs=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let coarse=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,,
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(ms,5520);memory :> bytes(obj,64);memory :> bytes(shaobj,105)]` in
  let frame=list_mk_icomb ",," [coarse;el 3 b] in
  let goal=mk_imp(list_mk_conj[g1;g2;layout;misc],list_mk_comb(h,[hd a;pre;post;frame])) in
  let wider=prove(list_mk_icomb "subsumed" [el 3 a;coarse],REWRITE_TAC(defs @ [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SUBSUMED_MAYCHANGE_TAC) in
  let coarse_stable=SPEC_ALL(noise_snow_domain_stable coarse defs areas) in
  let images=map noise_snow_image_read [candidate_dh_adapter_mc;candidate_snow_set_mc;candidate_memcpy_mc;cipher_write_handshake_mc] in
  let rules=images @ defs @ [NOISE_DH_RFC7748_RECLAMP;NOISE_DH_LANES;noise_writer_fixed_images;ALL;ALLPAIRS;C_ARGUMENTS;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let stage label th=MP_TAC(norm th) THEN ARM_BIGSTEP_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC label THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  let guard=ASSUME(fst(dest_imp goal)) in let a1,gs=CONJ_PAIR guard in let a2,gs=CONJ_PAIR gs in let ro,extra=CONJ_PAIR gs in
  let prefix=MATCH_MP ENSURES_FRAME_SUBSUMED (CONJ wider (MP first a1)) in
  let carried=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ (MP coarse_stable ro) prefix)) in
  GEN_ALL(prove(goal,DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN MP_TAC(norm extra) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
      [ASM_REWRITE_TAC images;ALL_TAC] THEN stage "s1" carried THEN stage "s2" (MP last a2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
