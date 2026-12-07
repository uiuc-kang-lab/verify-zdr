(* The real vtable call leaves the raw RFC 7748 result between the adapter's
   scalar and saved registers. Snow returns 255 for every computed point. *)
let CANDIDATE_DH_ADAPTER_RFC7748_CONTRIBUTION =
  let asp=`word_add work (word 1776):int64` in
  let first=SPECL[`0xb0ea80`;asp;`obj:int64`;`peerbuf:int64`] CANDIDATE_DH_ADAPTER_CALL in
  let method_=SPEC_ALL CANDIDATE_SNOW_DH_ADAPTER_ABI in
  let g1,e=dest_imp(concl first) and g2,_=dest_imp(concl method_) in
  let h,a=strip_comb e in let s,p=dest_abs(el 1 a) in
  let slots=vsubst[asp,`sp:int64`]noise_dh_adapter_slots in
  let bank=`read X19 s=tagged /\ read X21 s=obj /\ read X23 s=word 0xb41bd0 /\
           read X29 s=word_add work (word 1840)` in
  let pre=mk_abs(s,list_mk_conj[p;bank;slots;`noise_snow_dalek_domain s /\
    read(memory :> bytes256 obj) s=seedvalue /\ read(memory :> bytes256 peerbuf) s=raw`]) in
  let post=mk_abs(s,list_mk_conj[bank;slots;`read PC s=word(0xb0ea80+136) /\
    read SP s=word_add work (word 1776) /\ read X0 s=word 255 /\
    noise_dh_lanes (word_add work (word 1808)) (word(x25519_rfc7748_value seedvalue raw)) s`]) in
  let areas=`[(work:int64,1776);(word_add work (word 1808),32)]` in
  let layout=dalek_region_layout areas
    (mk_cons(mk_pair(`word 0xb0ea80:int64`,`476`)) noise_snow_regions) in
  let extra=`ALLPAIRS nonoverlapping [(word_add work (word 1808):int64,32)] [(obj,32);(peerbuf,32)]` in
  let goal=mk_imp(list_mk_conj[g1;g2;layout;extra],list_mk_comb(h,[hd a;pre;post;noise_dh_native_frame])) in
  let images=map noise_snow_image_read [candidate_dh_adapter_mc;candidate_dalek_clamp_mc;candidate_dalek_mul_mc;
    candidate_dalek_nth_mc;candidate_dalek_black_box_mc;candidate_dalek_differential_mc;candidate_dalek_pow2k_mc;
    candidate_dalek_fieldmul_mc;candidate_dalek_pow22501_mc;candidate_dalek_affine_mc;candidate_snow_dh_mc;candidate_mont_zeroize_mc] in
  let rules=images @ [noise_snow_dalek_domain;dalek_differential_code;dalek_inversion_code;DALEK_FIELD51_AT_COMPONENTS;
    NOISE_DH_LANES;C_ARGUMENTS;ALL;ALLPAIRS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
    MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) o REWRITE_RULE rules in
  let invoke name th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC CANDIDATE_DH_ADAPTER_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb0ea80) candidate_dh_adapter_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN invoke "s1" first THEN invoke "s2" method_ THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;
