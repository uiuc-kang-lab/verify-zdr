(* At the Snow call Dalek consumes the two copies in Snow's 128-byte frame.
   Its 32-byte encoding is copied verbatim before entering the wipe helper. *)
let NOISE_DH_LANES_FROM_NUMBER = prove
 (`!p n s. read (memory :> bytes(p,32)) s=n ==> noise_dh_lanes p (word n) s`,
  REWRITE_TAC[NOISE_DH_LANES;bytes256;READ_COMPONENT_COMPOSE;asword;through;read] THEN
  SIMP_TAC[]);;

let noise_dh_raw_return_with return_theorem raw_theorem =
  let caller_pc = `0xb41b34` in
  let raw = CONV_RULE(DEPTH_CONV NUM_RED_CONV)(INST
    [`word_add snowsp (word 32):int64`,`peer:int64`;
     `word_add snowsp (word 64):int64`,`seed:int64`;
     `snowsp:int64`,`output:int64`; `out:int64`,`r20:int64`;
     `word 32:int64`,`r19:int64`; `word(0xb41b34+64):int64`,`lr:int64`] (SPEC_ALL raw_theorem)) in
  let tail = CONV_RULE(DEPTH_CONV NUM_RED_CONV)(INST
    [caller_pc,`pc:num`; `snowsp:int64`,`sp:int64`;
     `word (x25519_rfc7748_value seedvalue raw):int256`,`x:int256`;
     `caller_fp:int64`,`fp:int64`;
     `caller_lr:int64`,`lr:int64`;
     `caller_r19:int64`,`r19:int64`;
     `caller_r20:int64`,`r20:int64`] (SPEC_ALL return_theorem)) in
  let raw_guard,raw_ens=dest_imp(concl raw) and tail_guard,tail_ens=dest_imp(concl tail) in
  let head,rargs=strip_comb raw_ens and _,cargs=strip_comb tail_ens in
  let raw_frame=el 3 rargs in
  let areas=`[(sp:int64,400);(low:int64,1104);(word_add snowsp (word 64):int64,32);
               (bb:int64,16);(asp:int64,208);(work:int64,1040);(snowsp:int64,32)]` in
  let inv=`\s. aligned_bytes_loaded s (word 0xb41b34) candidate_snow_dh_mc /\
              aligned_bytes_loaded s (word 0xb45e9c) candidate_mont_zeroize_mc /\
              noise_snow_saved snowsp caller_fp caller_lr caller_r19 caller_r20 s` in
  let targets=`[(word 0xb41b34:int64,156);(word 0xb45e9c,132);
                (word_add snowsp (word 96),8);(word_add snowsp (word 104),8);
                (word_add snowsp (word 112),8);(word_add snowsp (word 120),8)]` in
  let protect=dalek_region_layout areas targets in
  let expanded=REWRITE_CONV[dalek_full_loop_frame;dalek_loop_caller_frame;SOME_FLAGS] raw_frame in
  let frame=rhs(concl expanded) in
  let ro=dalek_framed_read frame [] areas `memory :> bytes(p:int64,n)` `n:num`
  and saved=dalek_framed_read frame [] areas `memory :> bytes64(p:int64)` `8` in
  let match_one (addr,len) =
    let same=if len=`8` then INST[addr,`p:int64`] saved
      else INST[addr,`p:int64`;len,`n:num`] ro in
    MP_TAC same THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC in
  let stable=prove(mk_imp(protect,vsubst[inv,`D:armstate->bool`;raw_frame,`action:armstate->armstate->bool`]
        `!s t:armstate. D s /\ action s t ==> D t`),
    REWRITE_TAC[ALL;ALLPAIRS;expanded;noise_snow_saved;noise_snow_image_read candidate_snow_dh_mc;
                noise_snow_image_read candidate_mont_zeroize_mc] THEN
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    EVERY(map (match_one o dest_pair) (dest_list targets)) THEN ASM_REWRITE_TAC[]) in
  let guard=list_mk_conj[raw_guard;protect;tail_guard;`word_add sp (word 400):int64=snowsp`] in
  let facts=CONJUNCTS(ASSUME guard) in
  let get g=if mem g (map concl facts) then find (fun th->concl th=g) facts
            else EQ_MP (SYM(REWRITE_CONV facts g)) TRUTH in
  let carried=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ(MP stable (get protect))(MP raw (get raw_guard)))) in
  let _,parts=strip_comb(concl carried) in
  let bridge=prove(mk_imp(guard,list_mk_comb(head,[hd parts;el 2 parts;el 2 cargs;el 3 cargs])),
    STRIP_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 cargs) THEN CONJ_TAC THENL
     [BETA_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NOISE_DH_LANES_FROM_NUMBER THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC tail THEN ASM_REWRITE_TAC[]]) in
  GEN_ALL(DISCH guard (MATCH_MP ENSURES_TRANS (CONJ carried (MP bridge (ASSUME guard)))));;

let noise_dh_raw_return = noise_dh_raw_return_with CANDIDATE_SNOW_DH_COMPLETE_RETURN;;

let CANDIDATE_SNOW_DH_RFC7748_RETURN = noise_dh_raw_return CANDIDATE_X25519_RFC7748;;
