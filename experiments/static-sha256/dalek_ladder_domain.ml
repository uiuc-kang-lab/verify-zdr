(* Instruction images and the field constant used by the in-place native
   differential step. Preserve these facts over the loop's stated footprints. *)
let dalek_differential_code = new_definition
 `dalek_differential_code s <=>
    aligned_bytes_loaded s (word 0xb45adc) candidate_dalek_differential_mc /\
    aligned_bytes_loaded s (word 0xb457d4) candidate_dalek_pow2k_mc /\
    aligned_bytes_loaded s (word 0xb45f20) candidate_dalek_fieldmul_mc /\
    dalek_field51_at (word 0xad4f98) (\i. if i=0 then 121666 else 0) s`;;

let dalek_differential_regions =
 `[(word 0xb45adc:int64,960);(word 0xb457d4,400);(word 0xb45f20,664);
   (word 0xad4f98,8);(word 0xad4fa0,8);(word 0xad4fa8,8);(word 0xad4fb0,8);(word 0xad4fb8,8)]`;;

let dalek_intercall_writes =
 `[(word_add sp (word 48):int64,160);(word_add sp (word 224):int64,8);(bb:int64,16)]`;;

let dalek_differential_frame_stable frame defs areas =
  let image_lengths = map (fun th -> CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` th))
    [candidate_dalek_differential_mc;candidate_dalek_pow2k_mc;candidate_dalek_fieldmul_mc] in
  let same = dalek_framed_read frame defs areas `memory :> bytes(p:int64,span)` `span:num`
  and limb = dalek_framed_read frame defs areas `memory :> bytes64(p:int64)` `8` in
  let use th = MP_TAC th THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALLPAIRS;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
  let keep pair = let p,n = dest_pair pair in use(INST [p,`p:int64`;n,`span:num`] same) in
  let keep_limb i = use(INST [mk_comb(`word:num->int64`,mk_small_numeral(0xad4f98+8*i)),`p:int64`] limb) in
  let claim = vsubst [frame,`frame:armstate->armstate->bool`]
    `!s t. dalek_differential_code s /\ frame s t ==> dalek_differential_code t` in
  GEN_ALL(prove(mk_imp(dalek_region_layout areas dalek_differential_regions,claim),
    REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
    REWRITE_TAC(dalek_differential_code::dalek_field51_at::DALEK_CODE_AS_MEMORY::image_lengths) THEN
    CONV_TAC (ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN EVERY(map keep (fst(chop_list 3 (dest_list dalek_differential_regions)))) THEN
    EVERY(map keep_limb (0--4)) THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_DALEK_INTERCALL_CODE_STABLE = dalek_differential_frame_stable
 `dalek_loop_caller_frame bb sp` [dalek_loop_caller_frame;SOME_FLAGS] dalek_intercall_writes;;

let CANDIDATE_DALEK_LOOP_CODE_STABLE = dalek_differential_frame_stable
 `dalek_full_loop_frame bb sp scratch n` [dalek_full_loop_frame;dalek_loop_caller_frame;SOME_FLAGS]
 (mk_list(dest_list dalek_intercall_writes @ [`(scratch:int64,n:num)`],`:int64#num`));;
