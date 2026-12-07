(* Both the most-significant digit and each lower digit use the same
   extended/Niels addition ABI. The caller's register dispatch leaves the
   two input points and both linked instruction images in memory. *)
let edwards_scalar_add_return_leaf leaf call return_offset =
 let s=`s:armstate` and offset=mk_small_numeral return_offset in
 let lr=mk_icomb(`word:num->int64`,mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),offset)) in
 let ext=INST[`sp:int64`,`caller_sp:int64`;`0xb46ff4`,`pc:num`;`addsp:int64`,`sp:int64`;lr,`lr:int64`;
    `word_add sp (word 1472):int64`,`point:int64`;`word_add sp (word 1792):int64`,`niels:int64`;
    `word_add sp (word 1632):int64`,`out:int64`](SPEC_ALL leaf) and base=SPEC_ALL call in
 let g1,c=dest_imp(concl base) and g2,d=dest_imp(concl ext) in let h,v=strip_comb c and _,w=strip_comb d in
 let guard=list_mk_conj[g1;g2;`word_add addsp (word 352):int64=sp`] in let ctx=ASSUME guard in
 let gp,gq=CONJ_PAIR ctx in let gl,top=CONJ_PAIR gq in
 let register t=is_eq t && try let f,a=strip_comb(lhs t) in f=`read:(armstate,int64)component->armstate->int64` &&
      mem(hd a)[`PC`;`SP`;`X0`;`X1`;`X8`;`X20`;`X21`;`X30`] with Failure _->false in
 let data=mk_abs(s,list_mk_conj(filter(fun t->not(register t))(conjuncts(snd(dest_abs(el 1 w)))))) in
 let fr=el 3 v in let stable=prove(vsubst[fr,`frame:armstate->armstate->bool`;data,`D:armstate->bool`]
     `!s t:armstate. D s /\ frame s t ==> D t`,BETA_TAC THEN MAP_EVERY X_GEN_TAC [`ss:armstate`;`tt:armstate`] THEN
   DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN MP_TAC(INST[`ss:armstate`,`s:armstate`;`tt:armstate`,`t:armstate`](edwards_no_memory fr)) THEN ASM_REWRITE_TAC[] THEN
   DISCH_TAC THEN REWRITE_TAC[edwards_add_leaf_code;DALEK_FIELD51_AT_COMPONENTS;DALEK_CODE_AS_MEMORY;READ_COMPONENT_COMPOSE] THEN
   ASM_REWRITE_TAC[]) in
 let first=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable(MP base gp))) and second=MP ext gl in let _,a=strip_comb(concl first) in
 let adapt=MP(prove(mk_imp(guard,list_mk_comb(h,[hd a;el 2 a;el 2 w;el 3 w])),DISCH_TAC THEN
   MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 w) THEN CONJ_TAC THENL
   [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[top] THEN ASM_REWRITE_TAC[];ACCEPT_TAC second]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ first adapt)));;
let edwards_scalar_add_return = edwards_scalar_add_return_leaf CANDIDATE_EDWARDS_ADD_ABI;;
let CANDIDATE_EDWARDS_SCALAR_FIRST_ADD_RETURN = edwards_scalar_add_return CANDIDATE_EDWARDS_SCALAR_FIRST_ADD_DISPATCH 844;;
let CANDIDATE_EDWARDS_SCALAR_DIGIT_ADD_RETURN = edwards_scalar_add_return CANDIDATE_EDWARDS_SCALAR_DIGIT_ADD_DISPATCH 1456;;
