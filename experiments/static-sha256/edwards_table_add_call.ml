(* The builder passes the original extended point and the previous table row to
   EdwardsPoint::add. Its real return provides a CompletedPoint at sp+1624. *)
let CANDIDATE_EDWARDS_TABLE_ADDED =
 let s=`s:armstate` and t=`t:armstate` and lookup=`word_add(word_add sp (word 16))off:int64` in
 let ext=INST[`0xb46ff4`,`pc:num`;`addsp:int64`,`sp:int64`;`word_add sp (word 1624):int64`,`out:int64`;
    lookup,`niels:int64`;`word(pc+800):int64`,`lr:int64`](SPEC_ALL CANDIDATE_EDWARDS_ADD_ABI) in
 let start=SPEC_ALL CANDIDATE_EDWARDS_TABLE_ADD_CALL in
 let gg,g=dest_imp(concl ext) and cg,c=dest_imp(concl start) in
 let guard=list_mk_conj[cg;`word_add addsp (word 352):int64=sp`;gg] in
 let gh,ga=strip_comb g and ch,ca=strip_comb c in
 let keep p=let h,a=strip_comb p in not(h=`(=):(int64)->int64->bool` && try let _,q=strip_comb(hd a) in
   mem(hd q)[`PC`;`SP`;`X0`;`X1`;`X8`;`X30`] with Failure _->false) in
 let data=list_mk_conj(filter keep(conjuncts(snd(dest_abs(el 1 ga))))) in
 let live=`read SP s=sp /\ read X25 s=word_add sp (word 1624) /\ read X26 s=off /\
    read X27 s=word_add sp (word 1464) /\ read X28 s=word_add sp (word 1304) /\ read X29 s=word_add sp (word 1792)` in
 let before=mk_abs(s,mk_conj(data,live)) and after=mk_abs(s,mk_conj(live,mk_eq(list_mk_icomb "read"[`X22`;s],lookup))) in
 let frame inv fr=vsubst[inv,`D:armstate->bool`;fr,`L:armstate->armstate->bool`] `!s t:armstate. D s /\ L s t ==> D t` in
 let start_frame=el 3 ca and add_frame=el 3 ga in
 let states=MAP_EVERY X_GEN_TAC [`ss:armstate`;`tt:armstate`] in
 let uv th=INST[`ss:armstate`,`s:armstate`;`tt:armstate`,`t:armstate`]th in
 let original=prove(frame before start_frame,states THEN BETA_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MP_TAC(uv(edwards_no_memory start_frame)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY(fun r->MP_TAC(uv(edwards_copy_read_reg start_frame [] r)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)[`SP`;`X25`;`X26`;`X27`;`X28`;`X29`] THEN
  REWRITE_TAC[edwards_add_leaf_code;DALEK_FIELD51_AT_COMPONENTS;DALEK_CODE_AS_MEMORY;READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[]) in
 let preserved=prove(frame after add_frame,states THEN BETA_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun r->MP_TAC(uv(edwards_copy_read_reg add_frame dalek_power_abi r)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
    [`SP`;`X22`;`X25`;`X26`;`X27`;`X28`;`X29`] THEN ASM_REWRITE_TAC[]) in
 let premise=ASSUME guard in let first=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ original(MP start(CONJUNCT1 premise)))) in
 let add=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ preserved(MP ext(CONJUNCT2(CONJUNCT2 premise))))) in
 let _,f=strip_comb(concl first) and _,a=strip_comb(concl add) in
 let adaptable=prove(mk_imp(guard,list_mk_comb(gh,[hd a;el 2 f;el 2 a;el 3 a])),STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 a) THEN CONJ_TAC THENL
   [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC add]) in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ first(MP adaptable premise))));;
