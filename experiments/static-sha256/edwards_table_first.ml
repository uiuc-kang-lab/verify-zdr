let edwards_table_prefix_frame =
 `MAYCHANGE[SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE[memory :> bytes(sp,1888);memory :> bytes(low,224)]`;;
let edwards_table_mul_data = new_definition
 `edwards_table_mul_data pc s <=> edwards_add_leaf_code s /\
    aligned_bytes_loaded s (word pc) candidate_edwards_table_mc /\
    dalek_field51_at (word 0xad4fe8) edwards_niels_twod s`;;
let EDWARDS_TABLE_MUL_STABLE =
 let writes=`[(sp:int64,1888);(low,224)]` and targets=`[(word 0xb45f20:int64,664);(word pc,1260);(word 0xad4fe8,40)]` in
 let same=dalek_framed_read edwards_table_prefix_frame [] writes in
 let image=same `memory :> bytes(p:int64,n)` `n:num` and cell=same `memory :> bytes64 p` `8` in
 let sizes=map(fun t->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` t))[candidate_dalek_fieldmul_mc;candidate_edwards_table_mc] in
 let use th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 GEN_ALL(prove(mk_imp(dalek_region_layout writes targets,
  vsubst[edwards_table_prefix_frame,`frame:armstate->armstate->bool`]
   `!s t. edwards_table_mul_data pc s /\ frame s t ==> edwards_table_mul_data pc t`),
  REWRITE_TAC([ALL;ALLPAIRS;edwards_table_mul_data;edwards_add_leaf_code;DALEK_CODE_AS_MEMORY;DALEK_FIELD51_AT_COMPONENTS] @ sizes) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  use(INST[`664`,`n:num`;`word 0xb45f20:int64`,`p:int64`]image) THEN
  use(INST[`1260`,`n:num`;`word pc:int64`,`p:int64`]image) THEN
  MAP_EVERY(fun k->use(INST[edwards_select_offset `word 0xad4fe8:int64` k,`p:int64`]cell)) [0;8;16;24;32] THEN ASM_REWRITE_TAC[]));;
(* The framed leaf explicitly returns both code images. Update the surviving
   register and memory hypotheses using the leaf's concrete MAYCHANGE relation. *)
let EDWARDS_TABLE_FRAMED_CALL_TAC =
 MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REWRITE_TAC[] THEN CONJ_TAC THENL
 [X_GEN_TAC `s0:armstate` THEN STRIP_TAC;
  CONJ_TAC THENL[SUBSUMED_MAYCHANGE_TAC THEN NO_TAC;ALL_TAC] THEN
  X_GEN_TAC `s0:armstate` THEN X_GEN_TAC `s1:armstate` THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN ASSUMPTION_STATE_UPDATE_TAC THEN DISCH_THEN(K ALL_TAC)];;
let CANDIDATE_EDWARDS_TABLE_FIRST_NIELS =
 let setup=SPEC_ALL CANDIDATE_EDWARDS_TABLE_INPUT in let _,q=dest_imp(concl setup) in let h,args=strip_comb q in
 let s,p=dest_abs(el 1 args) and _,endp=dest_abs(el 2 args) in
 let at a f=list_mk_comb(`dalek_field51_at`,[a;f;s]) in
 let entry=list_mk_conj(conjuncts p @ [`edwards_add_leaf_code s`;at `word_add point (word 120):int64` `t:num->num`;
   at `word 0xad4fe8:int64` `edwards_niels_twod`]) in
 let keep=filter(fun t->not(is_eq t && mem (lhs t) [`read PC s`;`read X0 s`;`read X1 s`;`read X8 s`;`read X30 s`]))(conjuncts endp) in
 let pre=mk_abs(s,entry) and mid=mk_abs(s,list_mk_conj(tl(conjuncts endp) @ [`edwards_add_leaf_code s`;
    at `word_add point (word 120):int64` `t:num->num`;at `word 0xad4fe8:int64` `edwards_niels_twod`])) in
 let post=mk_abs(s,list_mk_conj([`read PC s=word(pc+240)`;`aligned_bytes_loaded s (word pc) candidate_edwards_table_mc`;
   at `word_add sp (word 1744):int64` `dalek_square_limbs(dalek_mul_coeffs t edwards_niels_twod)`] @ keep)) in
 let bounds=`!i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 52 /\ t i<2 EXP 52` in
 let guard=mk_conj(`pc=0xb46b08 /\ aligned 16 (sp:int64) /\ aligned 16 low /\ word_add low (word 224)=sp /\
   nonoverlapping(sp,1888)(low,224) /\ ALLPAIRS nonoverlapping [(sp,1888);(low,224)]
     [(word pc,1260);(word 0xb45f20,664);(word 0xad4fe8,40);(point,160)]`,bounds) in
 let mul=SPECL[`0xb45f20`;`low:int64`;`word_add point (word 120):int64`;`word 0xad4fe8:int64`;
    `word_add sp (word 1744):int64`;`t:num->num`;`edwards_niels_twod`;`word(pc+240):int64`] CANDIDATE_DALEK_FIELDMUL in
 let stable=snd(dest_imp(concl(SPEC_ALL EDWARDS_TABLE_MUL_STABLE))) in
 let geo=REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `i:num`(ASSUME bounds)) THEN MP_TAC(SPEC `i:num`(CONJUNCT1 EDWARDS_NIELS_TWOD)) THEN ASM_ARITH_TAC;
  NONOVERLAPPING_TAC] in
 let use th=MP_TAC th THEN ANTS_TAC THENL[geo;DISCH_THEN(fun leaf->
   let fr=rand(concl leaf) in let sub=prove(vsubst[fr,`L:armstate->armstate->bool`;edwards_table_prefix_frame,`G:armstate->armstate->bool`]
     `(L:armstate->armstate->bool) subsumed G`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
   let run=BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ(ASSUME stable)(CONJ sub leaf))) in
   MP_TAC(REWRITE_RULE(edwards_table_mul_data::DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi)run) THEN
   REWRITE_TAC(DALEK_FIELD51_AT_COMPONENTS::dalek_power_abi) THEN
   EDWARDS_TABLE_FRAMED_CALL_TAC THEN
   ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH;GSYM edwards_add_leaf_code])] in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd args;pre;post;edwards_table_prefix_frame])),
  REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN SUBGOAL_THEN stable ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL EDWARDS_TABLE_MUL_STABLE) THEN geo;ALL_TAC] THEN
  REWRITE_TAC dalek_power_abi THEN ENSURES_SEQUENCE_TAC `0xb45f20` mid THEN CONJ_TAC THENL[use setup;use mul]));;
