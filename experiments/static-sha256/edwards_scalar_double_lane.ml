let edwards_scalar_double_layout = new_definition
 `edwards_scalar_double_layout sp deep <=>
   aligned 16 (deep:int64) /\ aligned 16 sp /\ word_add deep (word 416)=sp /\ nonoverlapping(deep,416)(sp,2016) /\
   ALLPAIRS nonoverlapping [(deep,416);(sp,2016)] [(word 0xb47268,1556);(word 0xb467b0,568);(word 0xb45f20,664);(word 0xb457d4,400)]`;;
let edwards_scalar_double_images = new_definition
 `edwards_scalar_double_images s <=> edwards_scalar_product_code 0xb47268 s /\
  aligned_bytes_loaded s (word 0xb467b0) candidate_edwards_double_mc /\ edwards_double_leaf_code s`;;
let edwards_scalar_double_state = new_definition
 `edwards_scalar_double_state sp p k s <=> edwards_scalar_double_images s /\ read PC s=word(0xb47268+(852+112*k)) /\
   read SP s=sp /\ read X20 s=word_add sp (word 1632) /\ read X21 s=word_add sp (word 1792) /\ read X29 s=word_add sp (word 1952) /\
   edwards_completed_at (word_add sp (word 1632)) p s`;;
let edwards_scalar_double_frame =
 `MAYCHANGE[X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE[
   memory :> bytes(deep,416);memory :> bytes(word_add sp (word 1344),120);
   memory :> bytes(word_add sp (word 1632),160);memory :> bytes(word_add sp (word 1792),160)]`;;
let EDWARDS_SCALAR_DOUBLE_CONTEXT =
 let c=`\s. edwards_scalar_double_images s /\ read SP s=sp /\ read X20 s=word_add sp (word 1632) /\
   read X21 s=word_add sp (word 1792) /\ read X29 s=word_add sp (word 1952)` in
 let f=edwards_scalar_double_frame and writes=`[(deep:int64,416);(word_add sp (word 1344),120);(word_add sp (word 1632),160);(word_add sp (word 1792),160)]` in
 let get=dalek_framed_read f dalek_power_abi writes `memory :> bytes(p:int64,n)` `n:num` in
 let sizes=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc))
    [candidate_edwards_scalar_mul_mc;candidate_edwards_double_mc;candidate_dalek_fieldmul_mc;candidate_dalek_pow2k_mc] in
 GEN_ALL(prove(mk_imp(`edwards_scalar_double_layout sp deep`, vsubst[f,`fr:armstate->armstate->bool`;c,`D:armstate->bool`]
  `!s t:armstate. D s /\ fr s t ==> D t`),BETA_TAC THEN
  REWRITE_TAC([edwards_scalar_double_layout;ALL;ALLPAIRS;edwards_scalar_double_images;edwards_scalar_product_code;edwards_double_leaf_code;
    edwards_add_leaf_code;DALEK_CODE_AS_MEMORY]@sizes) THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun r->MP_TAC(edwards_copy_read_reg f dalek_power_abi r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)[`SP`;`X20`;`X21`;`X29`] THEN
  MAP_EVERY(fun(p,n)->MP_TAC(INST[p,`p:int64`;n,`n:num`]get) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC])
  [`word 0xb47268:int64`,`1556`;`word 0xb467b0:int64`,`568`;`word 0xb45f20:int64`,`664`;`word 0xb457d4:int64`,`400`] THEN ASM_REWRITE_TAC[]));;
let CANDIDATE_EDWARDS_SCALAR_DOUBLE_LANE =
 let step=INST[`0xb47268`,`pc:num`;`word_add deep (word 192):int64`,`low:int64`;
    `word_add deep (word 96):int64`,`dblsp:int64`;`deep:int64`,`sqlo:int64`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_DOUBLE_STEP) in
 let p=`(a,b,c,d):(num->num)#(num->num)#(num->num)#(num->num)` and f=edwards_scalar_double_frame in
 let guard=mk_conj(`edwards_scalar_double_layout sp deep /\ k<4`,mk_comb(`edwards_completed_in_range`,p)) in
 let ctx=ASSUME guard in let layout=CONJUNCT1(CONJUNCT1 ctx) in
 let fit=MP(prove(mk_imp(guard,fst(dest_imp(concl step))),REWRITE_TAC[edwards_scalar_double_layout;edwards_completed_in_range;ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ALIGNED_WORD_TAC THEN NO_TAC;
   REWRITE_TAC[GSYM(ASSUME `word_add deep (word 416):int64=sp`);WORD_ADD_ASSOC_CONSTS;ARITH] THEN NONOVERLAPPING_TAC THEN NO_TAC;
   NONOVERLAPPING_TAC THEN NO_TAC;X_GEN_TAC `i:num` THEN DISCH_TAC THEN EVERY_ASSUM(fun h->try MP_TAC(SPEC `i:num` h) with Failure _->ALL_TAC) THEN ASM_ARITH_TAC;ASM_ARITH_TAC]))ctx in
 let raw=MP step fit in let h,w=strip_comb(concl raw) in
 let lift=MP(prove(mk_imp(guard,list_mk_comb(h,[hd w;el 1 w;el 2 w;f])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(el 3 w) THEN CONJ_TAC THENL
  [REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC raw]))ctx in
 let framed=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP(SPEC_ALL EDWARDS_SCALAR_DOUBLE_CONTEXT)layout)lift)) in let _,v=strip_comb(concl framed) in
 let st=mk_icomb(`edwards_scalar_double_state`,`sp:int64`) in let at q i=mk_icomb(mk_icomb(st,q),i) in
 let q=mk_icomb(`edwards_scalar_double_extended`,mk_icomb(`edwards_table_extended_limbs`,p)) in
 let core=GENL[`a:num->num`;`b:num->num`;`c:num->num`;`d:num->num`](prove(mk_imp(guard,list_mk_comb(h,[hd v;at p `k:num`;at q `SUC k`;f])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[el 1 v;el 2 v] THEN
  BETA_TAC THEN CONJ_TAC THENL[REWRITE_TAC[edwards_scalar_double_state;edwards_scalar_double_images;edwards_scalar_product_code;edwards_completed_at;
   WORD_ADD_ASSOC_CONSTS;ARITH] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN CONJ_TAC THENL
   [REWRITE_TAC[edwards_scalar_double_state;edwards_scalar_double_extended;edwards_table_extended_limbs;LET_DEF;LET_END_DEF;
    ARITH_RULE `852+112*SUC k=964+112*k`] THEN GEN_TAC THEN STRIP_TAC THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[edwards_scalar_double_layout]layout) THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH];
    ACCEPT_TAC framed])) in
 GEN_ALL(prove(vsubst[f,`frame:armstate->armstate->bool`]
  `!p. edwards_scalar_double_layout sp deep /\ k<4 /\ edwards_completed_in_range p ==> ensures arm
    (edwards_scalar_double_state sp p k)
    (edwards_scalar_double_state sp (edwards_scalar_double_extended(edwards_table_extended_limbs p)) (SUC k)) frame`,
  REWRITE_TAC[FORALL_PAIR_THM;CONJ_ASSOC] THEN MATCH_ACCEPT_TAC(REWRITE_RULE[CONJ_ASSOC] core)));;
