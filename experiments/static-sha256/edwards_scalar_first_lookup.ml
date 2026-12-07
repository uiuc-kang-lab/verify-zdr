let edwards_scalar_lookup_data = new_definition
 `edwards_scalar_lookup_data sp rows s <=> edwards_select_data 0xb4653c sp rows s /\
     read(memory :> bytes128(word 0x200510)) s=word 1`;;
let edwards_scalar_lookup_data_stable call =
 let frame=rand(snd(dest_imp(concl(SPEC_ALL call)))) in
 let writes=`[(word_add sp (word 1472):int64,160)]` and targets=`[(word 0xb4653c:int64,628);(word 0xb46528,20);(word 0x200510,16)]` in
 let get=dalek_framed_read frame [] writes in
 let lane=get `memory :> bytes64 p` `8` and pair=get `memory :> bytes128 p` `16` and code=get `memory :> bytes(p:int64,n)` `n:num` in
 let sizes=map(fun a->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` a))[candidate_edwards_select_mc;candidate_dalek_black_box_mc] in
 let apply th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 let row=`word_add sp (word(160*k)):int64` in let part th j=apply(INST[edwards_select_offset row (8*j),`p:int64`]th) in
 GEN_ALL(prove(mk_imp(dalek_region_layout writes targets,vsubst[frame,`frame:armstate->armstate->bool`]
  `!s t:armstate. edwards_scalar_lookup_data sp rows s /\ frame s t ==> edwards_scalar_lookup_data sp rows t`),
  REWRITE_TAC([ALL;ALLPAIRS;edwards_scalar_lookup_data;edwards_select_data;edwards_select_choice_code;DALEK_CODE_AS_MEMORY]@sizes) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun(p,n)->apply(INST[p,`p:int64`;n,`n:num`]code))[`word 0xb4653c:int64`,`628`;`word 0xb46528:int64`,`20`] THEN
  apply(INST[`word 0x200510:int64`,`p:int64`]pair) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[edwards_select_table] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:num`(REWRITE_RULE[edwards_select_table](ASSUME `edwards_select_table sp rows s`))) THEN
  ASM_REWRITE_TAC[edwards_select_table_row] THEN STRIP_TAC THEN
  MAP_EVERY(part pair)(map fst edwards_row_chunks) THEN MAP_EVERY(part lane)(map fst edwards_row_scalars) THEN ASM_REWRITE_TAC[]));;
let EDWARDS_SCALAR_FIRST_LOOKUP_DATA=edwards_scalar_lookup_data_stable CANDIDATE_EDWARDS_SCALAR_FIRST_SELECT_CALL;;
let edwards_scalar_invoke_lookup_leaf lookup call carry offset accumulator =
 let call=INST[`0xb47268`,`pc:num`](SPEC_ALL call) in
 let lr=vsubst[mk_small_numeral offset,`off:num`] `word(0xb47268+off):int64` in
 let callee=INST[lr,`lr:int64`](SPEC_ALL lookup) in
 let rows=`\i. edwards_niels_row(edwards_table_rows (x,y,z,w) i)` in
 let keep=INST[rows,`rows:num->num->int64`](SPEC_ALL carry) in
 let g,cs=dest_imp(concl call) and b,bs=dest_imp(concl callee) and gk,_=dest_imp(concl keep) in
 let extra=`word_add selsp (word 224):int64=sp /\ ALLPAIRS nonoverlapping
     [(selsp,224);(bb,16);(word_add sp (word 1792),160)] [(word_add sp (word 1472),160)]` in
 let guard=list_mk_conj[g;b;gk;extra] in let ctx=ASSUME guard in
 let g,rem=CONJ_PAIR ctx in let b,rem=CONJ_PAIR rem in let gk,extra_data=CONJ_PAIR rem in
 let first=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP keep gk)(MP call g))) and leaf=MP callee b in
 let f=rand(concl leaf) and pred=vsubst[accumulator,`q:(num->num)#(num->num)#(num->num)#(num->num)`] `\s. edwards_completed_at (word_add sp (word 1472)) q s` in
 let cell=dalek_framed_read f dalek_power_abi `[(selsp:int64,224);(bb,16);(word_add sp (word 1792),160)]` `memory :> bytes64 p` `8` in
 let eq=MP(prove(mk_imp(extra,vsubst[f,`frame:armstate->armstate->bool`;pred,`D:armstate->bool`]
  `!s t:armstate. D s /\ frame s t ==> D t`),BETA_TAC THEN
  REWRITE_TAC[ALL;ALLPAIRS;edwards_completed_at;edwards_scalar_identity;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY(fun i->MP_TAC(INST[edwards_select_offset `sp:int64` (1472+8*i),`p:int64`]cell) THEN
   ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC])(0--19) THEN ASM_REWRITE_TAC[]))extra_data in
 let second=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ eq leaf)) in
 let h,v=strip_comb(concl first) and _,w=strip_comb(concl second) in
 let adapted=MP(prove(mk_imp(guard,list_mk_comb(h,[hd v;el 2 v;el 2 w;el 3 w])),DISCH_TAC THEN
   MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 w) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[edwards_scalar_lookup_data;edwards_select_data] THEN GEN_TAC THEN STRIP_TAC THEN
    MP_TAC extra_data THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC second]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ first adapted)));;
let edwards_scalar_invoke_lookup = edwards_scalar_invoke_lookup_leaf CANDIDATE_EDWARDS_SCALAR_SIGNED_LOOKUP;;
let CANDIDATE_EDWARDS_SCALAR_FIRST_LOOKUP = edwards_scalar_invoke_lookup CANDIDATE_EDWARDS_SCALAR_FIRST_SELECT_CALL
 EDWARDS_SCALAR_FIRST_LOOKUP_DATA 824 `edwards_scalar_identity`;;
