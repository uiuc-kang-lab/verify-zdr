(* These are precisely the images and fixed tables consumed after Snow enters
   the raw Dalek wrapper. Their virtual addresses come from the linked image. *)
let noise_snow_dalek_domain = new_definition
 `noise_snow_dalek_domain s <=>
    aligned_bytes_loaded s (word 0xb45518) candidate_dalek_clamp_mc /\
    aligned_bytes_loaded s (word 0xb461b8) candidate_dalek_mul_mc /\
    aligned_bytes_loaded s (word 0xb46484) candidate_dalek_nth_mc /\
    aligned_bytes_loaded s (word 0xb46528) candidate_dalek_black_box_mc /\
    read (memory :> bytes128(word 0xad4f70)) s=word 1 /\
    read (memory :> bytes128(word 0xad4f80)) s=word 0 /\
    read (memory :> bytes128(word 0x200380)) s=word (256 * 2 EXP 64) /\
    dalek_differential_code s /\ dalek_inversion_code s /\
    aligned_bytes_loaded s (word 0xb41b34) candidate_snow_dh_mc /\
    aligned_bytes_loaded s (word 0xb45e9c) candidate_mont_zeroize_mc`;;
let noise_snow_regions =
 `[(word 0xb45518:int64,68);(word 0xb461b8,716);(word 0xb46484,164);(word 0xb46528,20);
   (word 0xb45adc,960);(word 0xb457d4,400);(word 0xb45f20,664);(word 0xb45384,404);(word 0xb455f0,484);
   (word 0xb41b34,156);(word 0xb45e9c,132);
   (word 0xad4f70,16);(word 0xad4f80,16);(word 0x200380,16);
   (word 0xad4f98,8);(word 0xad4fa0,8);(word 0xad4fa8,8);(word 0xad4fb0,8);(word 0xad4fb8,8)]`;;

let NOISE_SNOW_ENTER_REGISTERS =
  let _,body=strip_forall(concl CANDIDATE_SNOW_DH_ENTER) in let guard,e=dest_imp body in
  let head,parts=strip_comb e in
  let saved=map (fun i->parse_term(Printf.sprintf "read X%d s=r%d" i i)) (21--28) in
  let extend p cs=let s,q=dest_abs p in mk_abs(s,list_mk_conj(conjuncts q @ cs)) in
  let claim=mk_imp(guard,list_mk_comb(head,[hd parts;extend (el 1 parts) saved;
    extend (el 2 parts) (`read X29 s=word_add sp (word 96)`::saved);el 3 parts])) in
  GEN_ALL(prove(claim,REWRITE_TAC[ALL;ALLPAIRS;noise_dh_lanes;WORD_ADD_ASSOC_CONSTS;SOME_FLAGS] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_SNOW_DH_EXEC (1--16)));;

let noise_snow_domain_stable frame defs areas =
  let ro=dalek_framed_read frame defs areas `memory :> bytes(p:int64,n)` `n:num`
  and scalar=dalek_framed_read frame defs areas `memory :> bytes64(p:int64)` `8`
  and vector=dalek_framed_read frame defs areas `memory :> bytes128(p:int64)` `16` in
  let images=[candidate_dalek_clamp_mc;candidate_dalek_mul_mc;candidate_dalek_nth_mc;candidate_dalek_black_box_mc;
    candidate_dalek_differential_mc;candidate_dalek_pow2k_mc;candidate_dalek_fieldmul_mc;candidate_dalek_pow22501_mc;
    candidate_dalek_affine_mc;candidate_snow_dh_mc;candidate_mont_zeroize_mc] in
  let keep index (p,n)=let th=if index<11 then INST[p,`p:int64`;n,`n:num`] ro
       else INST[p,`p:int64`] (if index<14 then vector else scalar) in
    MP_TAC th THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC in
  let stable=vsubst[frame,`R:armstate->armstate->bool`]
    `!s t. noise_snow_dalek_domain s /\ R s t ==> noise_snow_dalek_domain t` in
  let regs=map dest_pair(dest_list noise_snow_regions) in
  GEN_ALL(prove(mk_imp(dalek_region_layout areas noise_snow_regions,stable),
    REWRITE_TAC [ALL;ALLPAIRS] THEN STRIP_TAC THEN
    REWRITE_TAC(noise_snow_dalek_domain::dalek_differential_code::dalek_inversion_code::
      DALEK_FIELD51_AT_COMPONENTS::map noise_snow_image_read images) THEN
    CONV_TAC(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    EVERY(map2 keep (0--(length regs-1)) regs) THEN ASM_REWRITE_TAC[]));;

let NOISE_SNOW_ENTER_STABLE =
  let _,p=strip_comb(snd(dest_imp(concl(SPEC_ALL NOISE_SNOW_ENTER_REGISTERS)))) in
  let frame=el 3 p and areas=`[(sp:int64,128)]` in
  noise_snow_domain_stable frame [SOME_FLAGS] areas;;

let NOISE_DH_NUM_FROM_LANES = prove
 (`!p (w:int256) s. noise_dh_lanes p w s ==> read (memory :> bytes(p,32)) s=val w`,
  REWRITE_TAC[NOISE_DH_LANES] THEN REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `val:int256->num`) THEN
  REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let noise_dh_join_entry whole =
  let entry=CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(INST
   [`0xb41b34`,`pc:num`; `snowsp:int64`,`sp:int64`; `peerbuf:int64`,`peer:int64`;
    `seedvalue:int256`,`sk:int256`;`raw:int256`,`u:int256`;
    `caller_fp:int64`,`fp:int64`;`caller_lr:int64`,`lr:int64`;
    `caller_r19:int64`,`r19:int64`;`caller_r20:int64`,`r20:int64`]
    (SPEC_ALL NOISE_SNOW_ENTER_REGISTERS)) in
  let domain=INST[`snowsp:int64`,`sp:int64`](SPEC_ALL NOISE_SNOW_ENTER_STABLE) in
  let body=INST[`word_add snowsp (word 96):int64`,`fp:int64`] (SPEC_ALL whole) in
  let eg,ee=dest_imp(concl entry) and dg,_=dest_imp(concl domain) and bg,be=dest_imp(concl body) in
  let guard=list_mk_conj[eg;dg;bg] in let g,d=CONJ_PAIR(ASSUME guard) in let k,_=CONJ_PAIR d in
  let prefix=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP domain k)(MP entry g))) in
  let h,p=strip_comb(concl prefix) and _,q=strip_comb be in
  let bridge=prove(mk_imp(guard,list_mk_comb(h,[hd p;el 2 p;el 2 q;el 3 q])),
    STRIP_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 q) THEN CONJ_TAC THENL
     [BETA_TAC THEN REWRITE_TAC[noise_snow_dalek_domain;noise_snow_saved] THEN GEN_TAC THEN STRIP_TAC THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN FIRST
       [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC;
        MATCH_MP_TAC NOISE_DH_NUM_FROM_LANES THEN ASM_REWRITE_TAC[] THEN NO_TAC;
        GEN_REWRITE_TAC I [GSYM NOISE_DH_LANES] THEN ASM_REWRITE_TAC[] THEN NO_TAC];
      MATCH_MP_TAC body THEN ASM_REWRITE_TAC[]]) in
  GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ prefix(MP bridge(ASSUME guard)))));;

let CANDIDATE_SNOW_DH_RFC7748 = noise_dh_join_entry CANDIDATE_SNOW_DH_RFC7748_RETURN;;
