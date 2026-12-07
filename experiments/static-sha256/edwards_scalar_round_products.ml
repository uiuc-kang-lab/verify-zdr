(* Convert the completed accumulator after its fourth double into the four
   extended fields consumed by the native lower-window selector and addition. *)
let edwards_scalar_body_state = new_definition
 `edwards_scalar_body_state sp point digits k off ptr q s <=>
   edwards_scalar_loop_data sp point digits s /\ read X22 s=word k /\ read PC s=word(0xb47268+off) /\
   edwards_completed_at (word_add sp (word ptr)) q s`;;
let EDWARDS_SCALAR_GROUP_CONTEXT =
 let f=edwards_scalar_group_frame and g=edwards_scalar_loop_frame in
 let d=`\s. edwards_scalar_loop_data sp point digits s /\ read X22 s=word k` in
 let sub=REWRITE_RULE[subsumed](prove(vsubst[f,`a:armstate->armstate->bool`;g,`b:armstate->armstate->bool`]
   `(a:armstate->armstate->bool) subsumed b`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC)) in
 let property=SPEC_ALL EDWARDS_SCALAR_LOOP_DATA_STABLE and saved=edwards_copy_read_reg f dalek_power_abi `X22` in
 GEN_ALL(prove(mk_imp(`edwards_scalar_loop_layout sp deep`,vsubst[f,`fr:armstate->armstate->bool`;d,`D:armstate->bool`]
   `!s t:armstate. D s /\ fr s t ==> D t`),DISCH_THEN(fun geometry->
  MAP_EVERY X_GEN_TAC[`s:armstate`;`t:armstate`] THEN BETA_TAC THEN DISCH_THEN(fun both->
   let data,r=CONJ_PAIR both in let original,ctr=CONJ_PAIR data in
   let larger=MATCH_MP sub r in let stable=MATCH_MP (MP property geometry)(CONJ original larger) in
   ACCEPT_TAC(CONJ stable(TRANS(MP saved r)ctr))))));;
let edwards_scalar_body_carry guard ctx point run =
 let h,args=strip_comb(concl run) and f=edwards_scalar_group_frame in
 let lift=MP(prove(mk_imp(guard,list_mk_comb(h,[hd args;el 1 args;el 2 args;f])),DISCH_TAC THEN
   MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(el 3 args) THEN CONJ_TAC THENL
   [REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC run]))ctx in
 let geometry=MP(prove(mk_imp(guard,`edwards_scalar_loop_layout sp deep`),STRIP_TAC THEN ASM_REWRITE_TAC[]))ctx in
 BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP(INST[point,`point:(num->num)#(num->num)#(num->num)#(num->num)`](SPEC_ALL EDWARDS_SCALAR_GROUP_CONTEXT))geometry)lift));;
let EDWARDS_SCALAR_BODY_GEOMETRY_TAC =
 REWRITE_TAC[edwards_scalar_loop_layout;edwards_select_layout;ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
 STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ALIGNED_WORD_TAC THEN NO_TAC;
  REWRITE_TAC[GSYM(ASSUME `word_add deep (word 576):int64=sp`);WORD_ADD_ASSOC_CONSTS;ARITH] THEN NONOVERLAPPING_TAC THEN NO_TAC;
  NONOVERLAPPING_TAC THEN NO_TAC;ASM_ARITH_TAC];;
let CANDIDATE_EDWARDS_SCALAR_ROUND_PRODUCTS =
 let p=`(a,b,c,d):(num->num)#(num->num)#(num->num)#(num->num)` in
 let raw=INST[`0xb47268`,`pc:num`;`4`,`k:num`;`word_add deep (word 352):int64`,`low:int64`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_EXTENDED_PRODUCTS) in
 let guard=mk_conj(`edwards_scalar_loop_layout sp deep`,mk_comb(`edwards_completed_in_range`,p)) in let ctx=ASSUME guard in
 let geom=REWRITE_RULE[FST;SND](MATCH_MP EDWARDS_TABLE_COMPLETED_BOUNDS(CONJUNCT2 ctx)) in
 let geo=REWRITE_RULE[edwards_scalar_loop_layout;ALL;ALLPAIRS](CONJUNCT1 ctx) in
 let admissible=MP(prove(mk_imp(guard,fst(dest_imp(concl raw))),DISCH_TAC THEN STRIP_ASSUME_TAC geom THEN STRIP_ASSUME_TAC geo THEN
  REWRITE_TAC[ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN REPEAT CONJ_TAC THEN FIRST
   [FIRST_ASSUM ACCEPT_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC THEN NO_TAC;
    GEN_TAC THEN DISCH_TAC THEN EVERY_ASSUM(fun h->try MP_TAC(SPEC `i:num` h) with Failure _->ALL_TAC) THEN ASM_ARITH_TAC]))ctx in
 let lift=edwards_scalar_body_carry guard ctx `point:(num->num)#(num->num)#(num->num)#(num->num)` (MP raw admissible) in let h,w=strip_comb(concl lift) in
 let before=vsubst[p,`q:(num->num)#(num->num)#(num->num)#(num->num)`] `edwards_scalar_body_state sp point digits k 1300 1632 q` and
 after=vsubst[p,`q:(num->num)#(num->num)#(num->num)#(num->num)`] `edwards_scalar_body_state sp point digits k 1364 1792 (edwards_table_extended_limbs q)` in
 let core=GENL[`a:num->num`;`b:num->num`;`c:num->num`;`d:num->num`](prove(mk_imp(guard,list_mk_comb(h,[hd w;before;after;el 3 w])),
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[el 1 w;el 2 w] THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[edwards_scalar_body_state;edwards_scalar_loop_data;edwards_scalar_product_code;edwards_completed_at;WORD_ADD_ASSOC_CONSTS;ARITH] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[edwards_scalar_body_state;edwards_table_extended_limbs;edwards_completed_at;LET_DEF;LET_END_DEF;WORD_ADD_ASSOC_CONSTS;ARITH] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC lift])) in
 GEN_ALL(prove(vsubst[edwards_scalar_group_frame,`fr:armstate->armstate->bool`]
  `!q. edwards_scalar_loop_layout sp deep /\ edwards_completed_in_range q ==>
     ensures arm (edwards_scalar_body_state sp point digits k 1300 1632 q)
       (edwards_scalar_body_state sp point digits k 1364 1792 (edwards_table_extended_limbs q)) fr`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MATCH_ACCEPT_TAC core));;
