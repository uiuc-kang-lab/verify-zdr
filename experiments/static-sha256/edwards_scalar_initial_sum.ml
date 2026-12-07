(* The first signed window includes the real linked selector and the actual
   addition of its result to the identity. Each retained code image is read
   from a region disjoint from the writes made by the scalar prologue. *)
let edwards_scalar_add_image = new_definition
 `edwards_scalar_add_image s <=> aligned_bytes_loaded s (word 0xb46ff4) candidate_edwards_add_mc /\ edwards_add_leaf_code s`;;
let EDWARDS_SCALAR_INITIAL_ADD_CODE =
 let run=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_NATIVE_WINDOWS in let f=rand(snd(dest_imp(concl run))) in
 let writes=`[(word_add sp (word 1952):int64,64);(tabsp,1888);(deep,576);(sp,1280);(word_add sp (word 1280),64)]` in
 let get=dalek_framed_read f dalek_power_abi writes `memory :> bytes(p:int64,n)` `n:num` in
 let lengths=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc))[candidate_edwards_add_mc;candidate_dalek_fieldmul_mc] in
 GEN_ALL(prove(mk_imp(dalek_region_layout `[(sp:int64,2016);(tabsp,1888);(deep,576)]` `[(word 0xb46ff4:int64,628);(word 0xb45f20,664)]`,
  vsubst[f,`fr:armstate->armstate->bool`] `!s t. edwards_scalar_add_image s /\ fr s t ==> edwards_scalar_add_image t`),
  REWRITE_TAC([ALL;ALLPAIRS;edwards_scalar_add_image;edwards_add_leaf_code;DALEK_CODE_AS_MEMORY]@lengths) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun(p,n)-> MP_TAC(INST[p,`p:int64`;n,`n:num`]get) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC])
   [`word 0xb46ff4:int64`,`628`;`word 0xb45f20:int64`,`664`] THEN ASM_REWRITE_TAC[]));;
let edwards_scalar_initial_sum add =
 let first=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_NATIVE_WINDOWS and
     lookup_code=SPEC_ALL EDWARDS_SCALAR_LOOKUP_IMAGE_STABLE and add_code=SPEC_ALL EDWARDS_SCALAR_INITIAL_ADD_CODE in
 let next=INST[`edwards_scalar_top raw`,`digit:byte`](SPEC_ALL add) in
 let a,_=dest_imp(concl first) and b,_=dest_imp(concl next) and c,_=dest_imp(concl lookup_code) and d,_=dest_imp(concl add_code) in
 let top=SPEC `raw:int256` EDWARDS_SCALAR_TOP_DIGIT in let _,legal=dest_imp(concl top) in
 let guard=list_mk_conj([a;c;d] @ subtract(conjuncts b)(conjuncts legal)) in let ctx=ASSUME guard in
 let known=MP top(MP(prove(mk_imp(guard,`val(raw:int256)<2 EXP 255`),STRIP_TAC THEN ASM_REWRITE_TAC[]))ctx) in
 let pass q=MP(prove(mk_imp(guard,q),STRIP_TAC THEN STRIP_ASSUME_TAC known THEN ASM_REWRITE_TAC[]))ctx in
 let run=MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP lookup_code(pass c))(MP first(pass a))) in
 let run=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP add_code(pass d))run)) and step=MP next(pass b) in
 let h,f=strip_comb(concl run) and _,r=strip_comb(concl step) in
 let adapted=MP(prove(mk_imp(guard,list_mk_comb(h,[hd f;el 2 f;el 2 r;el 3 r])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 r) THEN CONJ_TAC THENL
  [BETA_TAC THEN REWRITE_TAC[edwards_scalar_table_live;edwards_scalar_image;edwards_scalar_lookup_data;edwards_select_data;
    edwards_scalar_lookup_image;edwards_scalar_add_image] THEN GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS_SCALAR_TOP_IN_MEMORY];
   ACCEPT_TAC step]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ run adapted)));;
let CANDIDATE_EDWARDS_SCALAR_INITIAL_SUM = edwards_scalar_initial_sum CANDIDATE_EDWARDS_SCALAR_FIRST_ADDED;;
