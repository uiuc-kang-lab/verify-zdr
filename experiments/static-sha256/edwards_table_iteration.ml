let edwards_table_next = new_definition
 `edwards_table_next p r=edwards_niels_limbs(edwards_table_extended_limbs(edwards_completed_add_limbs p r))`;;
let edwards_table_parts q =
 let hd t=mk_icomb(`FST`,t) and tl t=mk_icomb(`SND`,t) in [hd q;hd(tl q);hd(tl(tl q));tl(tl(tl q))];;
let EDWARDS_TABLE_COMPLETED_COMPONENTS = prove
 (`!ptr q s. edwards_completed_at ptr q s <=>
    dalek_field51_at ptr (FST q) s /\ dalek_field51_at(word_add ptr (word 40))(FST(SND q)) s /\
    dalek_field51_at(word_add ptr (word 80))(FST(SND(SND q))) s /\ dalek_field51_at(word_add ptr (word 120))(SND(SND(SND q))) s`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_completed_at]);;
let EDWARDS_TABLE_COMPLETED_BOUNDS = prove
 (`!q. edwards_completed_in_range q ==> !i. i<5 ==> FST q i < 2 EXP 53 /\ FST(SND q)i<2 EXP 53 /\
      FST(SND(SND q))i<2 EXP 53 /\ SND(SND(SND q))i<2 EXP 53`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_completed_in_range] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_ARITH_TAC);;
let EDWARDS_TABLE_EXTENDED_PARTS = prove
 (`!q. edwards_table_extended_limbs q =
   (dalek_square_limbs(dalek_mul_coeffs (FST q)(SND(SND(SND q)))),
    dalek_square_limbs(dalek_mul_coeffs (FST(SND q))(FST(SND(SND q)))),
    dalek_square_limbs(dalek_mul_coeffs (FST(SND(SND q)))(SND(SND(SND q)))),
    dalek_square_limbs(dalek_mul_coeffs (FST q)(FST(SND q))))`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_table_extended_limbs;LET_DEF;LET_END_DEF]);;
let EDWARDS_TABLE_ADD_DATA_STABLE =
 let frame=rand(snd(dest_imp(concl(SPEC_ALL CANDIDATE_EDWARDS_TABLE_ADDED)))) in
 let writes=`[(addsp:int64,352);(low,224);(word_add sp (word 1624),160)]` in
 let targets=`[(word pc:int64,1260);(word 0xb45f20,664);(word 0xad4fe8,40)]` in
 let same=dalek_framed_read frame [] writes in let im=same `memory :> bytes(p:int64,n)` `n:num` and cell=same `memory :> bytes64 p` `8` in
 let sizes=map(fun h->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num`h))[candidate_edwards_table_mc;candidate_dalek_fieldmul_mc] in
 let use th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 GEN_ALL(prove(mk_imp(dalek_region_layout writes targets,vsubst[frame,`fr:armstate->armstate->bool`]
   `!s t. edwards_table_mul_data pc s /\ fr s t ==> edwards_table_mul_data pc t`),
  REWRITE_TAC([ALL;ALLPAIRS;edwards_table_mul_data;edwards_add_leaf_code;DALEK_CODE_AS_MEMORY;DALEK_FIELD51_AT_COMPONENTS]@sizes) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun p->let a,n=dest_pair p in use(INST[a,`p:int64`;n,`n:num`]im))(fst(chop_list 2(dest_list targets))) THEN
  MAP_EVERY(fun j->use(INST[edwards_select_offset `word 0xad4fe8:int64` (8*j),`p:int64`]cell))(0--4) THEN ASM_REWRITE_TAC[]));;
let CANDIDATE_EDWARDS_TABLE_ITERATION =
 let pcrow=`word_add (word_add sp (word 16))(word(160*k)):int64` and off=`word(160*k):int64` in
 let p=`(x,y,z,t):(num->num)#(num->num)#(num->num)#(num->num)` and n=`(ny,nm,nz,nt):(num->num)#(num->num)#(num->num)#(num->num)` in
 let completed=list_mk_comb(`edwards_completed_add_limbs`,[p;n]) in
 let add=INST[off,`off:int64`](SPEC_ALL CANDIDATE_EDWARDS_TABLE_ADDED) in
 let row=INST(([pcrow,`slot:int64`;`mulsp:int64`,`low:int64`] @ map2(fun l v->v,mk_var(l,`:num->num`))
    ["a";"b";"c";"d"](edwards_table_parts completed)))(SPEC_ALL CANDIDATE_EDWARDS_TABLE_BUILD_ROW) in
 let stable=SPEC_ALL EDWARDS_TABLE_ADD_DATA_STABLE in
 let gg=fst(dest_imp(concl add)) and rg=fst(dest_imp(concl row)) and sg=fst(dest_imp(concl stable)) in
 let rbound=last(conjuncts(fst(dest_conj rg))) in
 let guard=list_mk_conj[gg;sg;list_mk_conj(filter(fun t->not(aconv t rbound))(conjuncts rg))] in
 let ctx=ASSUME guard in let real=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP stable(CONJUNCT1(CONJUNCT2 ctx)))(MP add(CONJUNCT1 ctx)))) in
 let bound=last(CONJUNCTS(CONJUNCT1 ctx)) in
 let limits=MATCH_MP EDWARDS_TABLE_COMPLETED_BOUNDS(MP(SPECL[`x:num->num`;`y:num->num`;`z:num->num`;`t:num->num`;`ny:num->num`;`nm:num->num`;`nz:num->num`;`nt:num->num`]EDWARDS_COMPLETED_ADD_RANGES)bound) in
 let step=MP row(MP(prove(mk_imp(guard,rg),STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ACCEPT_TAC limits]))ctx) in
 let _,a=strip_comb(concl real) and h,r=strip_comb(concl step) in
 let adapted=MP(prove(mk_imp(guard,list_mk_comb(h,[hd r;el 2 a;el 2 r;el 3 r])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 r) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[edwards_table_mul_data;EDWARDS_TABLE_COMPLETED_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC step]))ctx in
 let all=MATCH_MP ENSURES_TRANS(CONJ real adapted) in let _,f=strip_comb(concl all) in
 let post=`\s. read PC s=word(pc+(if k=6 then 1212 else 776)) /\ read X26 s=word(160*(k+1)) /\
  edwards_native_table_row (word_add (word_add (word_add sp (word 16)) (word(160*k))) (word 160))
    (edwards_table_next (x,y,z,t) (ny,nm,nz,nt)) s` in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd f;el 1 f;post;el 3 f])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC(el 2 f) THEN CONJ_TAC THENL
   [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[edwards_native_table_row;edwards_table_next;EDWARDS_TABLE_EXTENDED_PARTS] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;GSYM ADD_ASSOC;ARITH]) THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;GSYM ADD_ASSOC;ARITH];
    ACCEPT_TAC all]));;
