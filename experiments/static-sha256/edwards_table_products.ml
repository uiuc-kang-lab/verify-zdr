(* The completed point returned by extended addition occupies sp+1624.
   Four field multiplications convert its coordinates to extended form. *)
let edwards_table_product_live =
 `read SP s=sp /\ read X25 s=word_add sp (word 1624) /\ read X27 s=word_add sp (word 1464) /\ read X29 s=word_add sp (word 1792)`;;
let edwards_table_product_schedule =
 let at=edwards_select_offset `sp:int64` in
 [(800,816,at 1464,at 1624,at 1744,`a:num->num`,`d:num->num`);
  (816,832,at 1504,at 1664,at 1704,`b:num->num`,`c:num->num`);
  (832,848,at 1544,at 1704,at 1744,`c:num->num`,`d:num->num`);
  (848,864,at 1584,at 1624,at 1664,`a:num->num`,`b:num->num`)];;
let edwards_table_product_regs (_,r,d,a,b,_,_) =
 vsubst[mk_small_numeral r,`r:num`;d,`d:int64`;a,`a:int64`;b,`b:int64`]
 `read X30 s=word(pc+r) /\ read X8 s=d /\ read X0 s=a /\ read X1 s=b`;;
let CANDIDATE_EDWARDS_TABLE_PRODUCT_CALLS =
 let each (o',r,_,_,_,_,_ as line)=let s=`s:armstate` in
  let pre=mk_abs(s,mk_conj(vsubst[mk_small_numeral o',`o':num`]
    `aligned_bytes_loaded s (word pc) candidate_edwards_table_mc /\ read PC s=word(pc+o')`,edwards_table_product_live)) in
  let post=mk_abs(s,mk_conj(`read PC s=word 0xb45f20`,edwards_table_product_regs line)) in
  GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
    `pc=0xb46b08 ==> ensures arm P Q (MAYCHANGE[PC;X0;X1;X8;X30] ,, MAYCHANGE[events])`,
    DISCH_THEN(fun loc->ARM_SIM_TAC CANDIDATE_EDWARDS_TABLE_EXEC (1--4) THEN
     REWRITE_TAC[loc;GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
     CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN TRY(CONV_TAC WORD_RULE)))) in
 map each edwards_table_product_schedule;;
let CANDIDATE_EDWARDS_TABLE_EXTEND =
 let s=`s:armstate` and domain=`edwards_table_mul_data pc s` in
 let at p f=list_mk_comb(`dalek_field51_at`,[p;f;s]) in
 let product a b=vsubst[a,`a:num->num`;b,`b:num->num`] `dalek_square_limbs(dalek_mul_coeffs a b)` in
 let inputs=List.concat(map(fun(_,_,_,p,q,a,b)->[at p a;at q b])edwards_table_product_schedule)
 and results=map(fun(_,_,d,_,_,a,b)-> at d(product a b))edwards_table_product_schedule in
 let vals i=fst(chop_list i results) @ snd(chop_list(2*i)inputs) in
 let mid facts=mk_abs(s,list_mk_conj(domain::edwards_table_product_live::facts)) in
 let pre=mk_abs(s,list_mk_conj([`aligned_bytes_loaded s (word pc) candidate_edwards_table_mc`;`read PC s=word(pc+800)`;domain;edwards_table_product_live] @ setify inputs))
 and post=mid(`read PC s=word(pc+864)`::results) in
 let guard=`pc=0xb46b08 /\ aligned 16 sp /\ aligned 16 low /\ word_add low (word 224):int64=sp /\
  nonoverlapping (sp,1888) (low,224) /\ ALLPAIRS nonoverlapping [(sp,1888);(low,224)]
     [(word pc,1260);(word 0xb45f20,664);(word 0xad4fe8,40)] /\
  (!i. i<5 ==> a i<2 EXP 53 /\ b i<2 EXP 53 /\ c i<2 EXP 53 /\ d i<2 EXP 53)` in
 let frame=`MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE[memory :> bytes(word_add sp (word 1464),160);memory :> bytes(low,224)]` in
 let stable=snd(dest_imp(concl(SPEC_ALL EDWARDS_TABLE_MUL_STABLE))) in
 let bounds=`!i. i<5 ==> a i<2 EXP 53 /\ b i<2 EXP 53 /\ c i<2 EXP 53 /\ d i<2 EXP 53` in
 let geo=REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST
   [FIRST_ASSUM ACCEPT_TAC;GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `i:num`(ASSUME bounds)) THEN ASM_ARITH_TAC;
    NONOVERLAPPING_TAC] in
 let use th=MP_TAC th THEN ANTS_TAC THENL [geo;DISCH_THEN(fun leaf->
   let fr=rand(concl leaf) in let inc=prove(vsubst[fr,`L:armstate->armstate->bool`;edwards_table_prefix_frame,`G:armstate->armstate->bool`]
      `(L:armstate->armstate->bool) subsumed G`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
   let th=BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ(ASSUME stable)(CONJ inc leaf))) in
   MP_TAC(REWRITE_RULE(edwards_table_mul_data::edwards_add_leaf_code::DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi)th) THEN
   REWRITE_TAC(edwards_table_mul_data::edwards_add_leaf_code::DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi) THEN
   EDWARDS_TABLE_FRAMED_CALL_TAC THEN
   ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH])] in
 let rec run i=let _,r,d,p,q,a,b as line=el i edwards_table_product_schedule in
  ENSURES_SEQUENCE_TAC `0xb45f20` (mid(edwards_table_product_regs line::vals i)) THEN CONJ_TAC THENL
   [use(SPEC_ALL(el i CANDIDATE_EDWARDS_TABLE_PRODUCT_CALLS));ALL_TAC] THEN
  let mul=SPECL[`0xb45f20`;`low:int64`;p;q;d;a;b;mk_icomb(`word:num->int64`,dalek_power_at r)] CANDIDATE_DALEK_FIELDMUL in
  if i=3 then use mul else ENSURES_SEQUENCE_TAC (dalek_power_at r)(mid(vals(i+1))) THEN CONJ_TAC THENL[use mul;run(i+1)] in
 GEN_ALL(prove(mk_imp(guard,vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`;frame,`frame:armstate->armstate->bool`]
     `ensures arm P Q frame`),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN SUBGOAL_THEN stable ASSUME_TAC THENL
     [MATCH_MP_TAC(SPEC_ALL EDWARDS_TABLE_MUL_STABLE) THEN geo;ALL_TAC] THEN REWRITE_TAC dalek_power_abi THEN run 0));;
