(* Locate the complete lower-loop frame and output field products in the
   fixed-base wrapper's 4,864-byte stack reservation. *)
let EDWARDS_FIXED_LOOP_LAYOUT = prove
 (`!bottom:int64. edwards_fixed_stack bottom ==>
    edwards_scalar_output_layout (word_add bottom (word 2464)) (word_add bottom (word 1888))
      (word_add bottom (word 4512))`,
  REWRITE_TAC[edwards_fixed_stack;edwards_scalar_output_layout;edwards_scalar_loop_layout;ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
  GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC]);;
let EDWARDS_FIXED_DOUBLE_IMAGES_STABLE =
 let f=rand(snd(dest_imp(concl(SPEC_ALL CANDIDATE_FIXED_BASE_SCALAR_LIVE)))) in
 let writes=`[(sp:int64,384);(seed,32)]` and targets=`[(word 0xb467b0:int64,568);(word 0xb457d4,400)]` in
 let get=dalek_framed_read f [] writes `memory :> bytes(p:int64,n)` `n:num` in
 let lengths=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc))[candidate_edwards_double_mc;candidate_dalek_pow2k_mc] in
 GEN_ALL(prove(mk_imp(dalek_region_layout writes targets,vsubst[f,`fr:armstate->armstate->bool`]
  `!s t. edwards_scalar_double_code s /\ fr s t ==> edwards_scalar_double_code t`),
  REWRITE_TAC([edwards_scalar_double_code;edwards_double_leaf_code;ALL;ALLPAIRS;DALEK_CODE_AS_MEMORY]@lengths) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY(fun pair->let p,n=dest_pair pair in
    MP_TAC(INST[p,`p:int64`;n,`n:num`]get) THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS];DISCH_TAC])(dest_list targets) THEN ASM_REWRITE_TAC[]));;
