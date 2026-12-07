(* The scalar multiplier converts a completed point (A,B,C,D) into the
   extended coordinates AD, BC, CD and AB at its caller's output pointer. *)
let edwards_scalar_product_code = new_definition
 `edwards_scalar_product_code pc s <=> edwards_add_leaf_code s /\
    aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc`;;
let edwards_scalar_product_frame =
 `MAYCHANGE[X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE[memory :> bytes(out,160);memory :> bytes(low,224)]`;;
let EDWARDS_SCALAR_PRODUCT_CODE_STABLE =
 let writes=`[(out:int64,160);(low,224)]` and targets=`[(word pc:int64,1556);(word 0xb45f20,664)]` in
 let get=dalek_framed_read edwards_scalar_product_frame dalek_power_abi writes `memory :> bytes(p:int64,n)` `n:num` in
 let sizes=map(fun th->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num`th))
    [candidate_edwards_scalar_mul_mc;candidate_dalek_fieldmul_mc] in
 GEN_ALL(prove(mk_imp(dalek_region_layout writes targets,vsubst[edwards_scalar_product_frame,`f:armstate->armstate->bool`]
  `!s t:armstate. edwards_scalar_product_code pc s /\ f s t ==> edwards_scalar_product_code pc t`),
  REWRITE_TAC([ALL;ALLPAIRS;edwards_scalar_product_code;edwards_add_leaf_code;DALEK_CODE_AS_MEMORY]@sizes) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun pair->let p,n=dest_pair pair in MP_TAC(INST[p,`p:int64`;n,`n:num`]get) THEN
     ASM_REWRITE_TAC[ALLPAIRS;ALL] THEN DISCH_TAC)(dest_list targets) THEN ASM_REWRITE_TAC[]));;
let CANDIDATE_EDWARDS_SCALAR_OUTPUT_PRODUCTS =
 let s=`s:armstate` and domain=`edwards_scalar_product_code pc s` in
 let live=`read SP s=sp /\ read X19 s=out /\ read X20 s=word_add sp (word 1632)` in
 let at p f=list_mk_comb(`dalek_field51_at`,[p;f;s]) in
 let coords=[`a:num->num`;`b:num->num`;`c:num->num`;`d:num->num`] in
 let line (start,dst,left,right)=
   let input n=edwards_select_offset `sp:int64` (1632+40*n) in
   (start,start+16,edwards_select_offset `out:int64` (40*dst),input left,input right,el left coords,el right coords) in
 let schedule=map line edwards_scalar_output_schedule in
 let inputs=List.concat(map(fun(_,_,_,l,r,a,b)->[at l a;at r b])schedule) in
 let product a b=vsubst[a,`a:num->num`;b,`b:num->num`] `dalek_square_limbs(dalek_mul_coeffs a b)` in
 let results=map(fun(_,_,dst,_,_,a,b)->at dst(product a b))schedule in
 let vals i=fst(chop_list i results) @ snd(chop_list(2*i)inputs) in
 let mid facts=mk_abs(s,list_mk_conj(domain::live::facts)) in
 let pre=mk_abs(s,list_mk_conj([`aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc`;`read PC s=word(pc+1468)`;domain;live] @ setify inputs)) and post=mid(`read PC s=word(pc+1532)`::results) in
 let guard=`pc=0xb47268 /\ aligned 16 low /\ word_add low (word 224):int64=sp /\
   nonoverlapping(low,224)(sp,2016) /\ nonoverlapping(out,160)(low,224) /\ nonoverlapping(out,160)(sp,2016) /\
   ALLPAIRS nonoverlapping [(out,160);(low,224)] [(word pc,1556);(word 0xb45f20,664)] /\
   (!i. i<5 ==> a i<2 EXP 53 /\ b i<2 EXP 53 /\ c i<2 EXP 53 /\ d i<2 EXP 53)` in
 let stable=snd(dest_imp(concl(SPEC_ALL EDWARDS_SCALAR_PRODUCT_CODE_STABLE))) in
 let bounds=last(conjuncts guard) and frame=edwards_scalar_product_frame in
 let geo=REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST
   [FIRST_ASSUM ACCEPT_TAC;GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `i:num`(ASSUME bounds)) THEN ASM_ARITH_TAC;
    NONOVERLAPPING_TAC] in
 let use th=MP_TAC th THEN ANTS_TAC THENL[geo;DISCH_THEN(fun leaf->
   let leaf_frame=rand(concl leaf) in let sub=prove(vsubst[leaf_frame,`L:armstate->armstate->bool`;frame,`F':armstate->armstate->bool`]
     `(L:armstate->armstate->bool) subsumed F'`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
   let lifted=BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ(ASSUME stable)(CONJ sub leaf))) in
   let defs=edwards_scalar_product_code::edwards_add_leaf_code::DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi in
   MP_TAC(REWRITE_RULE defs lifted) THEN REWRITE_TAC defs THEN EDWARDS_TABLE_FRAMED_CALL_TAC THEN
   ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH])] in
 let rec run i=let _,ret,dst,left,right,a,b as entry=el i schedule in
  ENSURES_SEQUENCE_TAC `0xb45f20` (mid(edwards_table_product_regs entry::vals i)) THEN CONJ_TAC THENL
   [use(SPEC_ALL(el i CANDIDATE_EDWARDS_SCALAR_OUTPUT_CALLS));ALL_TAC] THEN
  let mul=SPECL[`0xb45f20`;`low:int64`;left;right;dst;a;b;mk_icomb(`word:num->int64`,dalek_power_at ret)] CANDIDATE_DALEK_FIELDMUL in
  if i=3 then use mul else ENSURES_SEQUENCE_TAC (dalek_power_at ret)(mid(vals(i+1))) THEN CONJ_TAC THENL[use mul;run(i+1)] in
 GEN_ALL(prove(mk_imp(guard,vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`;frame,`F':armstate->armstate->bool`]
  `ensures arm P Q F'`),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN SUBGOAL_THEN stable ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL EDWARDS_SCALAR_PRODUCT_CODE_STABLE) THEN geo;ALL_TAC] THEN REWRITE_TAC dalek_power_abi THEN run 0));;
