(* Preserve the selector's two instruction images and its literals through
   the scalar multiplier's table construction and native carry propagation. *)
let edwards_scalar_lookup_image = new_definition
 `edwards_scalar_lookup_image s <=> aligned_bytes_loaded s (word 0xb4653c) candidate_edwards_select_mc /\
    edwards_select_choice_code s /\ read(memory :> bytes128(word 0x200510)) s=word 1 /\
    read(memory :> bytes128(word 0xad4fc0)) s=word 1 /\ read(memory :> bytes128(word 0xad4fd0)) s=word 0`;;
let edwards_scalar_readonly_regions=`[(word 0xb4653c:int64,628);(word 0xb46528,20);(word 0x200510,16);(word 0xad4fc0,16);(word 0xad4fd0,16)]`;;
let EDWARDS_SCALAR_LOOKUP_IMAGE_STABLE =
 let run=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_NATIVE_WINDOWS in let f=rand(snd(dest_imp(concl run))) in
 let ranges=`[(sp:int64,2016);(tabsp,1888);(deep,576)]` in
 let writes=`[(word_add sp (word 1952):int64,64);(tabsp,1888);(deep,576);(sp,1280);(word_add sp (word 1280),64)]` in
 let get=dalek_framed_read f dalek_power_abi writes in
 let pair=get `memory :> bytes128 p` `16` and image=get `memory :> bytes(p:int64,n)` `n:num` in
 let sizes=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc))[candidate_edwards_select_mc;candidate_dalek_black_box_mc] in
 let apply th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 GEN_ALL(prove(mk_imp(dalek_region_layout ranges edwards_scalar_readonly_regions,vsubst[f,`f:armstate->armstate->bool`]
  `!s t:armstate. edwards_scalar_lookup_image s /\ f s t ==> edwards_scalar_lookup_image t`),
  REWRITE_TAC([ALL;ALLPAIRS;edwards_scalar_lookup_image;edwards_select_choice_code;DALEK_CODE_AS_MEMORY]@sizes) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun(p,n)->apply(INST[p,`p:int64`;n,`n:num`]image))[`word 0xb4653c:int64`,`628`;`word 0xb46528:int64`,`20`] THEN
  MAP_EVERY(fun p->apply(INST[p,`p:int64`]pair))[`word 0x200510:int64`;`word 0xad4fc0:int64`;`word 0xad4fd0:int64`] THEN ASM_REWRITE_TAC[]));;
let CANDIDATE_EDWARDS_SCALAR_FIRST_SELECTED =
 let initial=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_NATIVE_WINDOWS and image=SPEC_ALL EDWARDS_SCALAR_LOOKUP_IMAGE_STABLE in
 let select=INST[`edwards_scalar_top raw`,`digit:byte`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_FIRST_LOOKUP) in
 let g1,_=dest_imp(concl initial) and g2,_=dest_imp(concl select) and gl,_=dest_imp(concl image) in
 let top=SPEC `raw:int256` EDWARDS_SCALAR_TOP_DIGIT in let _,legal=dest_imp(concl top) in
 let guard=list_mk_conj([g1;gl] @ subtract(conjuncts g2)(conjuncts legal)) in let ctx=ASSUME guard in
 let known=MP top(MP(prove(mk_imp(guard,`val(raw:int256)<2 EXP 255`),STRIP_TAC THEN ASM_REWRITE_TAC[]))ctx) in
 let pass q=MP(prove(mk_imp(guard,q),STRIP_TAC THEN STRIP_ASSUME_TAC known THEN ASM_REWRITE_TAC[]) )ctx in
 let first=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP image(pass gl))(MP initial(pass g1)))) and second=MP select(pass g2) in
 let h,f=strip_comb(concl first) and _,r=strip_comb(concl second) in
 let adapt=MP(prove(mk_imp(guard,list_mk_comb(h,[hd f;el 2 f;el 2 r;el 3 r])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 r) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[edwards_scalar_table_live;edwards_scalar_image;edwards_scalar_lookup_data;edwards_select_data;edwards_scalar_lookup_image] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS_SCALAR_TOP_IN_MEMORY];
    ACCEPT_TAC second]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ first adapt)));;
