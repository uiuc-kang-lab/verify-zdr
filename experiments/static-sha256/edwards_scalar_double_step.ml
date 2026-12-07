(* Each of the four double rounds executes three field products, copies
   their 15 limbs, and executes the native point double before returning. *)
let CANDIDATE_EDWARDS_SCALAR_DOUBLE_STEP =
 let conv=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_PRODUCTS and s=`s:armstate` in
 let mul a b=vsubst[a,`a:num->num`;b,`b:num->num`] `dalek_square_limbs(dalek_mul_coeffs a b)` in
 let x=mul `a:num->num` `d:num->num` and y=mul `b:num->num` `c:num->num` and z=mul `c:num->num` `d:num->num` in
 let dbl=INST[x,`x:num->num`;y,`y:num->num`;z,`z:num->num`;`sqlo:int64`,`low:int64`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_DOUBLE_RETURN) in
 let g1,c=dest_imp(concl conv) and g2,d=dest_imp(concl dbl) in let h,a=strip_comb c and _,b=strip_comb d in
 let writes=`[(word_add sp (word 1792):int64,160);(low,224)]` and targets=`[(word 0xb467b0:int64,568);(word 0xb457d4,400)]` in
 let layout=dalek_region_layout writes targets in
 let guard=list_mk_conj([g1] @ filter(fun t->not(is_forall t))(conjuncts g2) @ [layout]) in
 let ctx=ASSUME guard in let lift q=MP(prove(mk_imp(guard,q),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
   REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_ARITH_TAC;DALEK_DIFFERENTIAL_BOUND_TAC;NONOVERLAPPING_TAC]))ctx in
 let domain=`\s. aligned_bytes_loaded s (word 0xb467b0) candidate_edwards_double_mc /\ edwards_double_leaf_code s` in
 let fr=el 3 a in let get=dalek_framed_read fr dalek_power_abi writes `memory :> bytes(p:int64,n)` `n:num` in
 let lengths=map(fun th->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` th))[candidate_edwards_double_mc;candidate_dalek_pow2k_mc] in
 let stable=MP(prove(mk_imp(layout,vsubst[fr,`fr:armstate->armstate->bool`;domain,`D:armstate->bool`]
  `!s t:armstate. D s /\ fr s t ==> D t`),BETA_TAC THEN REWRITE_TAC([ALL;ALLPAIRS;DALEK_CODE_AS_MEMORY;edwards_double_leaf_code]@lengths) THEN
   STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   MAP_EVERY(fun(p,n)->MP_TAC(INST[p,`p:int64`;n,`n:num`]get) THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC)
     [`word 0xb467b0:int64`,`568`;`word 0xb457d4:int64`,`400`] THEN ASM_REWRITE_TAC[]))(lift layout) in
 let first=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable(MP conv(lift g1)))) and second=MP dbl(lift g2) in let _,f=strip_comb(concl first) in
 let adapt=MP(prove(mk_imp(guard,list_mk_comb(h,[hd f;el 2 f;el 2 b;el 3 b])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[edwards_scalar_product_code;edwards_scalar_projective_at;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC second]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ first adapt)));;
