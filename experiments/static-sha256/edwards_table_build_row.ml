(* From the group addition's returned CompletedPoint, execute all five linked
   field multiplies and insert the resulting 20 words in the next table slot. *)
let CANDIDATE_EDWARDS_TABLE_BUILD_ROW =
 let product x y=vsubst[x,`x:num->num`;y,`y:num->num`] `dalek_square_limbs(dalek_mul_coeffs x y)` in
 let vals=map(fun(_,_,_,_,_,a,b)->product a b)edwards_table_product_schedule in
 let fill=INST(map2(fun n term->term,mk_var(n,`:num->num`))["x";"y";"z";"t"]vals)(SPEC_ALL CANDIDATE_EDWARDS_TABLE_INSERT) in
 let ext=SPEC_ALL CANDIDATE_EDWARDS_TABLE_EXTEND in
 let guard=mk_conj(fst(dest_imp(concl ext)),`k<7 /\
   nonoverlapping(word_add slot (word 160):int64,160)(word pc,1260) /\
   nonoverlapping(word_add slot (word 160),160)(word_add sp (word 1304),160)`) in
 let ctx=ASSUME guard in let real=MP ext(CONJUNCT1 ctx) in let frame=rand(concl real) in
 let stable=prove(vsubst[frame,`F':armstate->armstate->bool`]
   `!s t. (read X22 s=slot /\ read X26 s=word(160*k) /\ read X28 s=word_add sp (word 1304)) /\ F' s t
      ==> read X22 t=slot /\ read X26 t=word(160*k) /\ read X28 t=word_add sp (word 1304)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY(fun r->MP_TAC(edwards_copy_read_reg frame dalek_power_abi r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
     [`X22`;`X26`;`X28`] THEN ASM_REWRITE_TAC[]) in
 let d=`\s. read X22 s=slot /\ read X26 s=word(160*k) /\ read X28 s=word_add sp (word 1304)` in
 let _,r=strip_comb(concl real) in let inst=ISPECL[hd r;el 1 r;el 2 r;frame;d] ENSURES_FRAME_INVARIANT in
 let first=BETA_RULE(MATCH_MP (BETA_RULE inst)(CONJ stable real)) in
 let second=MP fill(MP(prove(mk_imp(guard,fst(dest_imp(concl fill))),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;DALEK_DIFFERENTIAL_BOUND_TAC;NONOVERLAPPING_TAC]))ctx) in
 let _,r=strip_comb(concl first) and h,a=strip_comb(concl second) in
 let adapted=MP(prove(mk_imp(guard,list_mk_comb(h,[hd a;el 2 r;el 2 a;el 3 a])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 a) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[edwards_table_mul_data;WORD_ADD_ASSOC_CONSTS;ARITH] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC second]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ first adapted)));;
