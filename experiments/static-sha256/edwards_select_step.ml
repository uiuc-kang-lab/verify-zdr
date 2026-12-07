let edwards_select_table_row = new_definition
 (mk_iff(list_mk_comb(mk_var("edwards_select_table_row",`:int64->(num->int64)->armstate->bool`),
  [`row:int64`;`b:num->int64`;`s:armstate`]),edwards_select_row_at `row:int64` `b:num->int64`));;
let edwards_select_accumulator = new_definition
 (mk_iff(list_mk_comb(mk_var("edwards_select_accumulator",`:int64->(num->int64)->armstate->bool`),
  [`sp:int64`;`a:num->int64`;`s:armstate`]),edwards_select_acc `sp:int64` `a:num->int64`));;
let edwards_select_choice_code = new_definition
 `edwards_select_choice_code s <=> aligned_bytes_loaded s (word 0xb46528) candidate_dalek_black_box_mc`;;
let edwards_select_step_frame =
 `MAYCHANGE[PC;SP;X0;X8;X9;X10;X11;X12;X13;X20;X21;X22;X23;X27;X28;X30] ,,
  MAYCHANGE[Q0;Q1;Q2;Q3;Q4] ,, MAYCHANGE SOME_FLAGS ,,
  MAYCHANGE[memory :> bytes(sp,128);memory :> bytes(bb,16)] ,, MAYCHANGE[events]`;;
let EDWARDS_SCAN_CODE_STABLE =
 let writes=`[(sp:int64,128);(bb,16)]` in
 let same=dalek_framed_read edwards_select_step_frame [SOME_FLAGS] writes `memory :> bytes(p:int64,n)` `n:num` in
 let n=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_dalek_black_box_mc) in
 GEN_ALL(prove(mk_imp(dalek_region_layout writes `[(word 0xb46528:int64,20)]`,
  vsubst[edwards_select_step_frame,`frame:armstate->armstate->bool`]
   `!s t. edwards_select_choice_code s /\ frame s t ==> edwards_select_choice_code t`),
  REWRITE_TAC[ALL;ALLPAIRS;edwards_select_choice_code;DALEK_CODE_AS_MEMORY;n] THEN REPEAT STRIP_TAC THEN
  MP_TAC(INST[`word 0xb46528:int64`,`p:int64`;`20`,`n:num`] same) THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]));;
let CANDIDATE_EDWARDS_SELECT_SCAN_STEP =
 let s=`s:armstate` and dom=`edwards_select_choice_code s` and take=`j:num=mag` in
 let base=
 `read SP s=sp /\ read X29 s=word_add sp (word 128) /\ read X27 s=word_add row (word 128) /\
   read X28 s=word j /\ edwards_select_table_row row b s /\ edwards_select_accumulator sp a s` in
 let pre=mk_abs(s,list_mk_conj[
  `aligned_bytes_loaded s (word pc) candidate_edwards_select_mc`;`read PC s=word(pc+112)`;
  `read X25 s=word_zx(edwards_select_sign neg) /\ read X26 s=word_zx(word_add(edwards_select_sign neg)(edwards_select_signed neg mag))`;
   base;dom]) in
 let middle values=mk_abs(s,list_mk_conj(base::dom::values)) in
 let post=mk_abs(s,list_mk_conj[
  `read PC s=word(pc+if j=8 then 332 else 112) /\ read X27 s=word_add row (word 288) /\ read X28 s=word(j+1) /\
   read SP s=sp /\ edwards_select_accumulator sp (\k. if (j:num)=mag then b k else a k) s`;dom]) in
 let stable=snd(dest_imp(concl(SPEC_ALL EDWARDS_SCAN_CODE_STABLE))) in
 let guard=`pc=0xb4653c /\ mag<9 /\ 1<=j /\ j<=8 /\ aligned 16 sp /\ aligned 16 bb /\ word_add bb (word 16):int64=sp /\
    ALLPAIRS nonoverlapping [(sp,128);(bb,16)] [(word pc,628);(word 0xb46528,20);(row,160)] /\
    nonoverlapping (sp,128) (bb,16)` in
 let simp=[SOME_FLAGS;edwards_select_table_row;edwards_select_accumulator] in
 let geo=REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN FIRST
   [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[GSYM WORD_ADD;ARITH] THEN NO_TAC;ASM_ARITH_TAC;NONOVERLAPPING_TAC] in
 let use h=let fr=rand(concl h) in
   let inc=prove(vsubst[fr,`L:armstate->armstate->bool`;edwards_select_step_frame,`G:armstate->armstate->bool`]
     `(L:armstate->armstate->bool) subsumed G`,REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC) in
   let th=BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ(ASSUME stable)(CONJ inc h))) in
   MP_TAC(REWRITE_RULE simp th) THEN REWRITE_TAC simp THEN ARM_ENSURES_SUBSUBLEMMA_TAC
    [CONJ(fst CANDIDATE_EDWARDS_SELECT_EXEC) TRUTH] "s0" "s1" THEN
   ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH] THEN
   TRY(FIRST_ASSUM(MATCH_ACCEPT_TAC o REWRITE_RULE[edwards_select_choice_code])) THEN
   TRY(ASM_CASES_TAC take THEN ASM_REWRITE_TAC[BITVAL_CLAUSES;ARITH] THEN CONV_TAC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[GSYM edwards_select_choice_code] in
 let machine th=MP_TAC th THEN ANTS_TAC THENL[geo;DISCH_THEN use] in
 let claim=vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`;edwards_select_step_frame,`C:armstate->armstate->bool`] `ensures arm P Q C` in
 GEN_ALL(prove(mk_imp(guard,claim),
  REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN SUBGOAL_THEN stable ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL EDWARDS_SCAN_CODE_STABLE) THEN geo;ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `0xb46528` (middle[`read X0 s=word(bitval((j:num)=mag)) /\ read X30 s=word(pc+132)`]) THEN CONJ_TAC THENL
   [machine(SPEC_ALL CANDIDATE_EDWARDS_SELECT_EQUAL_CALL);ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc+132` (middle[`read X0 s=word(bitval((j:num)=mag))`]) THEN CONJ_TAC THENL
   [machine(SPECL[`0xb46528`;`bb:int64`;`word(pc+132):int64`;`word(bitval((j:num)=mag)):byte`] CANDIDATE_DALEK_CHOICE_ID);
    machine(INST[take,`take:bool`](SPEC_ALL CANDIDATE_EDWARDS_SELECT_ROW))]));;
