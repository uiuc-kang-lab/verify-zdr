(* The first signed lookup returns one projective Niels addend. Apply the
   actual native addition to that addend and the initialized Edwards identity. *)
let edwards_scalar_add_selected lookup add_call extended =
 let start=SPEC_ALL lookup in
 let selrow=`edwards_select_signed_row (edwards_digit_negative digit)
       (edwards_select_chosen (\i. edwards_niels_row(edwards_table_rows(x,y,z,w)i))(edwards_digit_magnitude digit))` in
 let coord n=if n=0 then vsubst[selrow,`row:num->int64`] `\i. val((row:num->int64)i)` else
    vsubst[selrow,`row:num->int64`;mk_small_numeral n,`n:num`] `\i. val((row:num->int64)(n+i))` in
 let zero=`\i:num. 0` and one=`\i:num. if i=0 then 1 else 0` in
 let ex,ey,ez,et=if extended then
  `ex:num->num`,`ey:num->num`,`ez:num->num`,`et:num->num` else zero,one,one,zero in
 let extguard=`edwards_table_extended_ok(ex,ey,ez,et)` in
 let add=INST[`0xb47268`,`pc:num`;ex,`x:num->num`;ey,`y:num->num`;ez,`z:num->num`;et,`t:num->num`;
    coord 0,`ny:num->num`;coord 5,`nm:num->num`;coord 10,`nz:num->num`;coord 15,`nt:num->num`](SPEC_ALL add_call) in
 let g1,c=dest_imp(concl start) and g2,d=dest_imp(concl add) in let h,a=strip_comb c and _,b=strip_comb d in
 let writes=`[(word_add sp (word 1472):int64,160);(selsp,224);(bb,16);(word_add sp (word 1792),160)]` in
 let layout=dalek_region_layout writes `[(word 0xb47268:int64,1556);(word 0xb46ff4,628);(word 0xb45f20,664)]` in
 let guard=list_mk_conj([g1;layout] @ (if extended then [extguard] else []) @ filter(fun t->not(is_forall t))(conjuncts g2)) in let ctx=ASSUME guard in
 let ranged=MP(SPECL[`(x,y,z,w):(num->num)#(num->num)#(num->num)#(num->num)`;`edwards_digit_magnitude digit`;`edwards_digit_negative digit`] EDWARDS_SCALAR_LOOKUP_RANGE)
   (MP(prove(mk_imp(guard,`edwards_table_extended_ok(x,y,z,w) /\ edwards_digit_magnitude digit<9`),STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(CONJUNCT1(UNDISCH(SPEC_ALL EDWARDS_SIGNED_BYTE_SELECTOR)) |> DISCH_ALL) THEN ASM_REWRITE_TAC[]))ctx) in
 let pass q=MP(prove(mk_imp(guard,q),STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;
   X_GEN_TAC `i:num` THEN DISCH_TAC THEN MP_TAC(SPEC `i:num`(REWRITE_RULE[edwards_scalar_word_fields;edwards_table_lookup_ok]ranged)) THEN
    (if extended then MP_TAC(SPEC `i:num`(REWRITE_RULE[edwards_table_extended_ok](ASSUME extguard))) else ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN ASM_ARITH_TAC]))ctx in
 let f=el 3 a and dom=`\s. aligned_bytes_loaded s (word 0xb47268) candidate_edwards_scalar_mul_mc /\
   aligned_bytes_loaded s (word 0xb46ff4) candidate_edwards_add_mc /\ edwards_add_leaf_code s /\ read X29 s=word_add sp (word 1952)` in
 let get=dalek_framed_read f dalek_power_abi writes `memory :> bytes(p:int64,n)` `n:num` in
 let lens=map(fun t->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` t))[candidate_edwards_scalar_mul_mc;candidate_edwards_add_mc;candidate_dalek_fieldmul_mc] in
 let stable=MP(prove(mk_imp(layout,vsubst[f,`fr:armstate->armstate->bool`;dom,`D:armstate->bool`]
    `!s t:armstate. D s /\ fr s t ==> D t`),BETA_TAC THEN
   REWRITE_TAC([ALL;ALLPAIRS;DALEK_CODE_AS_MEMORY;edwards_add_leaf_code]@lens) THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(edwards_copy_read_reg f dalek_power_abi `X29`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   MAP_EVERY(fun(p,n)->MP_TAC(INST[p,`p:int64`;n,`n:num`]get) THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC)
    [`word 0xb47268:int64`,`1556`;`word 0xb46ff4:int64`,`628`;`word 0xb45f20:int64`,`664`] THEN ASM_REWRITE_TAC[]))(pass layout) in
 let first=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable(MP start(pass g1)))) and second=MP add(pass g2) in
 let _,r=strip_comb(concl first) in
 let adapt=MP(prove(mk_imp(guard,list_mk_comb(h,[hd r;el 2 r;el 2 b;el 3 b])),STRIP_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
  EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL[
   BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(fun t->if fst(strip_comb(concl t))=`edwards_select_output` then ASSUME_TAC(MATCH_MP EDWARDS_SCALAR_LOOKUP_FIELDS t) else failwith "selected row") THEN
   RULE_ASSUM_TAC(REWRITE_RULE[edwards_scalar_identity;edwards_scalar_word_fields;edwards_completed_at]) THEN
   ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH];ACCEPT_TAC second]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ first adapt)));;
let CANDIDATE_EDWARDS_SCALAR_FIRST_ADDED = edwards_scalar_add_selected
 CANDIDATE_EDWARDS_SCALAR_FIRST_LOOKUP CANDIDATE_EDWARDS_SCALAR_FIRST_ADD_RETURN false;;
