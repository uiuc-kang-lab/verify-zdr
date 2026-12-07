(* Preserve the additional doubling images through native table construction
   and recoding, then expose the exact bytes consumed by all signed windows. *)
let edwards_scalar_double_code = new_definition
 `edwards_scalar_double_code s <=> aligned_bytes_loaded s (word 0xb467b0) candidate_edwards_double_mc /\ edwards_double_leaf_code s`;;
let EDWARDS_SCALAR_PREFIX_DOUBLE_CODE =
 let run=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_NATIVE_WINDOWS in let f=rand(snd(dest_imp(concl run))) in
 let areas=`[(word_add sp (word 1952):int64,64);(tabsp,1888);(deep,576);(sp,1280);(word_add sp (word 1280),64)]` in
 let get=dalek_framed_read f dalek_power_abi areas `memory :> bytes(p:int64,n)` `n:num` in
 let lens=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc))[candidate_edwards_double_mc;candidate_dalek_pow2k_mc] in
 GEN_ALL(prove(mk_imp(dalek_region_layout `[(sp:int64,2016);(tabsp,1888);(deep,576)]` `[(word 0xb467b0:int64,568);(word 0xb457d4,400)]`,
  vsubst[f,`fr:armstate->armstate->bool`]`!s t. edwards_scalar_double_code s /\ fr s t ==> edwards_scalar_double_code t`),
  REWRITE_TAC([edwards_scalar_double_code;edwards_double_leaf_code;DALEK_CODE_AS_MEMORY;ALL;ALLPAIRS]@lens) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun(p,n)->MP_TAC(INST[p,`p:int64`;n,`n:num`]get) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC])
   [`word 0xb467b0:int64`,`568`;`word 0xb457d4:int64`,`400`] THEN ASM_REWRITE_TAC[]));;
let CANDIDATE_EDWARDS_SCALAR_LOOP_READY =
 let native=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_NATIVE_WINDOWS in
 let images=map SPEC_ALL[EDWARDS_SCALAR_LOOKUP_IMAGE_STABLE;EDWARDS_SCALAR_INITIAL_ADD_CODE;EDWARDS_SCALAR_PREFIX_DOUBLE_CODE] in
 let guards=map(fst o dest_imp o concl)(native::images) in let guard=list_mk_conj guards in let ctx=ASSUME guard in
 let pass q=MP(prove(mk_imp(guard,q),STRIP_TAC THEN ASM_REWRITE_TAC[]))ctx in
 let result=itlist(fun th run->BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP th(pass(fst(dest_imp(concl th)))))run)))
    images (MP native(pass(hd guards))) in
 let h,r=strip_comb(concl result) and s=`s:armstate` in let q=mk_abs(s,mk_conj(
    `edwards_scalar_ready_state sp (x,y,z,w) (edwards_scalar_digit_array raw) s`,edwards_scalar_live s)) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd r;el 1 r;q;el 3 r])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
   EXISTS_TAC(el 2 r) THEN BETA_TAC THEN CONJ_TAC THENL
    [REWRITE_TAC[edwards_scalar_ready_state;edwards_scalar_resident_data;edwards_scalar_product_code;edwards_scalar_lookup_data;
      edwards_select_data;edwards_scalar_add_image;edwards_scalar_lookup_image;edwards_scalar_double_code;edwards_scalar_table_live;edwards_scalar_image] THEN
     GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS_SCALAR_DIGIT_ARRAY_MEMORY];
     ACCEPT_TAC result]));;
