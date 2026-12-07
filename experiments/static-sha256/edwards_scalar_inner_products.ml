(* Each group of three products returns projective AD, BC, CD. At the
   fifth conversion the extra AB field is needed for an extended addend. *)
let edwards_scalar_inner_products extended =
 let s=`s:armstate` and domain=`edwards_scalar_product_code pc s` in
 let off n=mk_comb(mk_comb(`(+):num->num->num`,mk_small_numeral n),`112*k`) in
 let pc delta=mk_icomb(`word:num->int64`,mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),delta)) in
 let where delta=mk_eq(`read PC s`,pc delta) in
 let at p f=list_mk_comb(`dalek_field51_at`,[p;f;s]) and slot=edwards_select_offset `sp:int64` in
 let coords=[`a:num->num`;`b:num->num`;`c:num->num`;`d:num->num`] in
 let items=if extended then [0,0,3;1,1,2;2,2,3;3,0,1] else [0,0,3;1,1,2;2,2,3] in
 let inputs=List.concat(map(fun(_,l,r)->[at(slot(1632+40*l))(el l coords);at(slot(1632+40*r))(el r coords)])items) in
 let results=map(fun(j,l,r)->at(slot(1792+40*j))(vsubst[el l coords,`a:num->num`;el r coords,`b:num->num`]
   `dalek_square_limbs(dalek_mul_coeffs a b)`))items in
 let vals i=fst(chop_list i results) @ snd(chop_list(2*i)inputs) in
 let mid facts=mk_abs(s,list_mk_conj(domain::edwards_scalar_projective_live::facts)) in
 let first=mk_abs(s,list_mk_conj([`aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc`;where(off 852);domain;edwards_scalar_projective_live] @ setify inputs))
 and post=mid(where(off(852+16*length items))::results) in
 let bound=`!i. i<5 ==> a i<2 EXP 53 /\ b i<2 EXP 53 /\ c i<2 EXP 53 /\ d i<2 EXP 53` in
 let guard=list_mk_conj[(if extended then `k=4` else `k<5`);`pc=0xb47268 /\ aligned 16 low /\ word_add low (word 224):int64=sp /\
   nonoverlapping(low,224)(sp,2016) /\ ALLPAIRS nonoverlapping [(sp,2016);(low,224)] [(word pc,1556);(word 0xb45f20,664)]`;bound] in
 let dst=slot 1792 in let frame=vsubst[dst,`out:int64`]edwards_scalar_product_frame in
 let dom=INST[dst,`out:int64`](SPEC_ALL EDWARDS_SCALAR_PRODUCT_CODE_STABLE) in let stable=snd(dest_imp(concl dom)) in
 let geo=REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST
  [FIRST_ASSUM ACCEPT_TAC;GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `i:num`(ASSUME bound)) THEN ASM_ARITH_TAC;NONOVERLAPPING_TAC] in
 let use th=MP_TAC th THEN ANTS_TAC THENL[geo;DISCH_THEN(fun leaf->
   let fr=rand(concl leaf) in let sub=prove(vsubst[fr,`frv:armstate->armstate->bool`;frame,`G:armstate->armstate->bool`]
      `(frv:armstate->armstate->bool) subsumed G`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
   let lift=BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ(ASSUME stable)(CONJ sub leaf))) in
   let defs=edwards_scalar_product_code::edwards_add_leaf_code::DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi in
   MP_TAC(REWRITE_RULE defs lift) THEN REWRITE_TAC defs THEN EDWARDS_TABLE_FRAMED_CALL_TAC THEN
   ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH])] in
 let rec run i=let _,l,r=el i items in let dst=slot(1792+40*i) and lptr=slot(1632+40*l) and rptr=slot(1632+40*r)
   and ret=off(868+16*i) in
  let args=vsubst[pc ret,`lr:int64`;dst,`dst:int64`;lptr,`l:int64`;rptr,`r:int64`]
   `read X30 s=lr /\ read X8 s=dst /\ read X0 s=l /\ read X1 s=r` in
  let setup=if i=3 then SPEC_ALL CANDIDATE_EDWARDS_SCALAR_EXTENDED_T else
   MP(SPEC_ALL(el i [CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_X;CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_Y;CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_Z]))(ASSUME `k<5`) in
  ENSURES_SEQUENCE_TAC `0xb45f20` (mid(args::vals i)) THEN CONJ_TAC THENL[use setup;ALL_TAC] THEN
  let mul=SPECL[`0xb45f20`;`low:int64`;lptr;rptr;dst;el l coords;el r coords;pc ret]CANDIDATE_DALEK_FIELDMUL in
  if i+1=length items then use mul else
    ENSURES_SEQUENCE_TAC (rand(pc ret)) (mid(vals(i+1))) THEN CONJ_TAC THENL[use mul;run(i+1)] in
 GEN_ALL(prove(mk_imp(guard,vsubst[first,`P:armstate->bool`;post,`Q:armstate->bool`;frame,`frv:armstate->armstate->bool`]`ensures arm P Q frv`),
  REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN SUBGOAL_THEN `k<5` ASSUME_TAC THENL[ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN stable ASSUME_TAC THENL[MATCH_MP_TAC dom THEN geo;ALL_TAC] THEN REWRITE_TAC dalek_power_abi THEN run 0));;
let CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_PRODUCTS = edwards_scalar_inner_products false;;
let CANDIDATE_EDWARDS_SCALAR_EXTENDED_PRODUCTS = edwards_scalar_inner_products true;;
