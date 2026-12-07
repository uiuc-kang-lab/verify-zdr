let CANDIDATE_EDWARDS_TABLE_CONVERT =
 let setup=SPEC_ALL CANDIDATE_EDWARDS_TABLE_CONVERT_CALL in let _,q=dest_imp(concl setup) in let h,r=strip_comb q in
 let s,entry=dest_abs(el 1 r) and _,at_call=dest_abs(el 2 r) in
 let at p f=list_mk_comb(`dalek_field51_at`,[p;f;s]) in
 let saved=`read SP s=sp /\ read X22 s=slot /\ read X26 s=off /\ edwards_table_mul_data pc s` in
 let t_at=at `word_add sp (word 1584):int64` `t:num->num` in
 let pre=mk_abs(s,list_mk_conj(conjuncts entry @ [saved;t_at])) in
 let mid=mk_abs(s,list_mk_conj(tl(conjuncts at_call) @ [saved;t_at])) in
 let keep=filter(fun t->not(is_eq t && mem(lhs t)[`read PC s`;`read X0 s`;`read X1 s`;`read X8 s`;`read X30 s`]))(conjuncts at_call) in
 let post=mk_abs(s,list_mk_conj([`read PC s=word(pc+1080)`;saved;
     at `word_add sp (word 1424):int64` `dalek_square_limbs(dalek_mul_coeffs t edwards_niels_twod)`] @ keep)) in
 let bounds=`!i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 52 /\ t i<2 EXP 52` in
 let guard=mk_conj(`pc=0xb46b08 /\ aligned 16 (sp:int64) /\ aligned 16 low /\ word_add low (word 224):int64=sp /\
   nonoverlapping(sp,1888)(low,224) /\ ALLPAIRS nonoverlapping [(sp,1888);(low,224)]
     [(word pc,1260);(word 0xb45f20,664);(word 0xad4fe8,40)]`,bounds) in
 let frame=`MAYCHANGE [X18;X19;X20;X21;X23;X24;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [memory :> bytes(word_add sp (word 1304),40);memory :> bytes(word_add sp (word 1384),80);memory :> bytes(low,224)]` in
 let mul=SPECL[`0xb45f20`;`low:int64`;`word_add sp (word 1584):int64`;`word 0xad4fe8:int64`;
    `word_add sp (word 1424):int64`;`t:num->num`;`edwards_niels_twod`;`word(pc+1080):int64`] CANDIDATE_DALEK_FIELDMUL in
 let stable=snd(dest_imp(concl(SPEC_ALL EDWARDS_TABLE_MUL_STABLE))) in
 let geo=REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `i:num`(ASSUME bounds)) THEN MP_TAC(SPEC `i:num`(CONJUNCT1 EDWARDS_NIELS_TWOD)) THEN ASM_ARITH_TAC;
  NONOVERLAPPING_TAC] in
 let use th=MP_TAC th THEN ANTS_TAC THENL[geo;DISCH_THEN(fun leaf->
   let fr=rand(concl leaf) in let sub=prove(vsubst[fr,`L:armstate->armstate->bool`;edwards_table_prefix_frame,`G:armstate->armstate->bool`]
     `(L:armstate->armstate->bool) subsumed G`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
   let run=BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ(ASSUME stable)(CONJ sub leaf))) in
   MP_TAC(REWRITE_RULE(edwards_table_mul_data::edwards_add_leaf_code::DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi)run) THEN
   REWRITE_TAC(edwards_table_mul_data::edwards_add_leaf_code::DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi) THEN EDWARDS_TABLE_FRAMED_CALL_TAC THEN
   ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH])] in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd r;pre;post;frame])),
  REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN SUBGOAL_THEN stable ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL EDWARDS_TABLE_MUL_STABLE) THEN geo;ALL_TAC] THEN
  REWRITE_TAC dalek_power_abi THEN ENSURES_SEQUENCE_TAC `0xb45f20` mid THEN CONJ_TAC THENL[use setup;use mul]));;
