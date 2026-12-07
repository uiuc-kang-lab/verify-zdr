(* Copy the complete projective addend, execute the real linked doubling,
   and return the completed Edwards point at the scalar multiplier's next PC. *)
let CANDIDATE_EDWARDS_SCALAR_DOUBLE_RETURN =
 let call=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_DOUBLE_CALL and s=`s:armstate` in
 let geom,c=dest_imp(concl call) in let h,v=strip_comb c in
 let dbl=INST[`0xb467b0`,`pc:num`;`dblsp:int64`,`sp:int64`;`word_add sp (word 1344):int64`,`point:int64`;
   `word_add sp (word 1632):int64`,`out:int64`;`word(pc+(964+112*k)):int64`,`lr:int64`](SPEC_ALL CANDIDATE_EDWARDS_DOUBLE_ABI) in
 let gd,_=dest_imp(concl dbl) in let extra=`word_add dblsp (word 320):int64=sp /\
   ALLPAIRS nonoverlapping [(word_add sp (word 1344),120)] [(word 0xb467b0,568);(word 0xb457d4,400)]` in
 let guard=list_mk_conj[geom;gd;extra] in let ctx=ASSUME guard in let left=CONJUNCT1 ctx and yz=CONJUNCT2 ctx in
 let first=MP call left and second=MP dbl(CONJUNCT1 yz) in
 let domain=`\s. aligned_bytes_loaded s (word 0xb467b0) candidate_edwards_double_mc /\ edwards_double_leaf_code s` in
 let frame=el 3 v and writes=`[(word_add sp (word 1344):int64,120)]` in
 let code=dalek_framed_read frame [] writes `memory :> bytes(p:int64,n)` `n:num` in
 let sizes=map(fun a->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` a))[candidate_edwards_double_mc;candidate_dalek_pow2k_mc] in
 let stable=MP(prove(mk_imp(extra,vsubst[domain,`D:armstate->bool`;frame,`frv:armstate->armstate->bool`]
   `!s t:armstate. D s /\ frv s t ==> D t`),BETA_TAC THEN
   REWRITE_TAC([ALL;ALLPAIRS;edwards_double_leaf_code;DALEK_CODE_AS_MEMORY]@sizes) THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   MAP_EVERY(fun(p,n)->MP_TAC(INST[p,`p:int64`;n,`n:num`]code) THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC)
     [`word 0xb467b0:int64`,`568`;`word 0xb457d4:int64`,`400`] THEN ASM_REWRITE_TAC[]))(CONJUNCT2 yz) in
 let framed=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable first)) in let _,a=strip_comb(concl framed) and _,b=strip_comb(concl second) in
 let adapted=MP(prove(mk_imp(guard,list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[edwards_scalar_projective_at;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
    GEN_TAC THEN STRIP_TAC THEN MP_TAC(CONJUNCT2 yz) THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC second]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ framed adapted)));;
