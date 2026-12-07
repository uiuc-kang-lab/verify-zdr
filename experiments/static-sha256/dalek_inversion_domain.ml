(* Fixed linked images needed simultaneously by the projective-to-affine
   wrapper and its exponentiation, repeated-square and multiplication calls. *)
let dalek_inversion_code = new_definition
 `dalek_inversion_code s <=>
    aligned_bytes_loaded s (word 0xb45384) candidate_dalek_pow22501_mc /\
    aligned_bytes_loaded s (word 0xb457d4) candidate_dalek_pow2k_mc /\
    aligned_bytes_loaded s (word 0xb45f20) candidate_dalek_fieldmul_mc /\
    aligned_bytes_loaded s (word 0xb455f0) candidate_dalek_affine_mc`;;

let dalek_inversion_regions =
 `[(word 0xb45384:int64,404);(word 0xb457d4,400);(word 0xb45f20,664);(word 0xb455f0,484)]`;;

let DALEK_CODE_AS_MEMORY = prove
 (`!s p mc. aligned_bytes_loaded s p mc <=>
    4 divides val p /\ read (memory :> bytes(p,LENGTH mc)) s = num_of_bytelist mc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;bytelist;READ_COMPONENT_COMPOSE;through;read] THEN
  AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
    SIMP_TAC[NUM_OF_BYTELIST_OF_NUM;MOD_LT;READ_BYTES_BOUND_ALT];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]);;

let dalek_region_layout areas targets =
  list_mk_comb(`ALLPAIRS nonoverlapping:(int64#num)list->(int64#num)list->bool`,[areas;targets]);;

let dalek_framed_read frame frame_defs areas component size =
  let read_at s = list_mk_icomb "read" [component;s] in
  let region = mk_list([mk_pair(`p:int64`,size)],`:int64#num`) in
  prove(mk_imp(mk_conj(dalek_region_layout areas region,
      list_mk_comb(frame,[`s:armstate`;`t:armstate`])),
    mk_eq(read_at `t:armstate`,read_at `s:armstate`)),
    REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC(frame_defs @ [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC]) THEN
    PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC);;

let dalek_code_frame_stable frame areas claim =
  let same = dalek_framed_read frame [] areas `memory :> bytes(p:int64,n)` `n:num` in
  let lengths = map (fun th -> CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` th))
    [candidate_dalek_pow22501_mc;candidate_dalek_pow2k_mc;candidate_dalek_fieldmul_mc;candidate_dalek_affine_mc] in
  let keep pair = let p,n = dest_pair pair in
    MP_TAC(INST [p,`p:int64`;n,`n:num`] same) THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC in
  GEN_ALL(prove(mk_imp(dalek_region_layout areas dalek_inversion_regions, vsubst [`dalek_inversion_code`,`D:armstate->bool`] claim),
    REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
    REWRITE_TAC(dalek_inversion_code::DALEK_CODE_AS_MEMORY::lengths) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN EVERY(map keep (dest_list dalek_inversion_regions)) THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_DALEK_POWER_CODE_STABLE = dalek_code_frame_stable dalek_power_frame
 `[(sp:int64,816);(aux:int64,224);(dst:int64,80)]` dalek_power_domain_stable;;
let CANDIDATE_DALEK_AFFINE_CODE_STABLE = dalek_code_frame_stable dalek_affine_value_frame
 `[(sp:int64,208);(work:int64,1040);(out:int64,32)]` dalek_affine_domain_stable;;
