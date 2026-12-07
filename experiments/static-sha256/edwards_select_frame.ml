let edwards_select_data = new_definition
 `edwards_select_data pc table rows s <=>
   aligned_bytes_loaded s (word pc) candidate_edwards_select_mc /\
   edwards_select_choice_code s /\ edwards_select_table table rows s`;;
let edwards_select_saved = new_definition
 (mk_iff(list_mk_comb(mk_var("edwards_select_saved",`:int64->int64->bool->num->int64->int64->int64->int64->int64->int64->int64->int64->int64->int64->int64->int64->armstate->bool`),
  [`sp:int64`;`out:int64`;`neg:bool`;`mag:num`] @ map (fun(n,_)->edwards_saved_register n) edwards_select_slots @ [`s:armstate`]),
  list_mk_conj[`read X19 s=out /\ read X24 s=word_zx(edwards_select_signed neg mag)`;edwards_save_slots edwards_select_slots]));;
let edwards_select_saved_at s=list_mk_comb(`edwards_select_saved`,
 [`sp:int64`;`out:int64`;`neg:bool`;`mag:num`] @ map(fun(n,_)->edwards_saved_register n)edwards_select_slots @ [s]);;
let EDWARDS_SELECT_INIT_DATA_STABLE =
 let _,g=dest_imp(concl(SPEC_ALL CANDIDATE_EDWARDS_SELECT_INIT)) in let frame=rand g in
 let writes=`[(sp:int64,224)]` in
 let size c=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` c) in
 let bulk=dalek_framed_read frame [] writes `memory :> bytes(p:int64,n)` `n:num`
 and pair=dalek_framed_read frame [] writes `memory :> bytes128 p` `16`
 and lane=dalek_framed_read frame [] writes `memory :> bytes64 p` `8` in
 let stay th=MP_TAC th THEN ANTS_TAC THENL
  [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 let local j th=let row=`word_add table (word(160*k)):int64` in
   stay(INST[edwards_select_offset row (8*j),`p:int64`]th) in
 GEN_ALL(prove(mk_imp(dalek_region_layout writes edwards_scan_targets,
  vsubst[frame,`frame:armstate->armstate->bool`]
   `!s t. edwards_select_data pc table rows s /\ frame s t ==> edwards_select_data pc table rows t`),
 REWRITE_TAC[ALL;ALLPAIRS;edwards_select_data;edwards_select_choice_code;DALEK_CODE_AS_MEMORY;
    size candidate_edwards_select_mc;size candidate_dalek_black_box_mc] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
 MAP_EVERY(fun(p,n)->stay(INST[p,`p:int64`;n,`n:num`]bulk))
    [`word pc:int64`,`628`;`word 0xb46528:int64`,`20`] THEN ASM_REWRITE_TAC[] THEN
 REWRITE_TAC[edwards_select_table] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
 SUBGOAL_THEN `nonoverlapping (sp:int64,224) (word_add table (word(160*k)),160)` ASSUME_TAC THENL
   [NONOVERLAPPING_TAC;ALL_TAC] THEN
 FIRST_ASSUM(fun h->let x=SPEC `k:num` (REWRITE_RULE[edwards_select_table]h) in
   STRIP_ASSUME_TAC(REWRITE_RULE[edwards_select_table_row](MP x (ASSUME`k<8`)))) THEN
 MAP_EVERY (fun(j,_)->local j pair) edwards_row_chunks THEN MAP_EVERY (fun(j,_)->local j lane) edwards_row_scalars THEN
 ASM_REWRITE_TAC[edwards_select_table_row]));;
let EDWARDS_SELECT_SCAN_SAVED_STABLE =
 let frame=edwards_select_step_frame in let writes=edwards_scan_writes in
 let lane=dalek_framed_read frame [SOME_FLAGS] writes `memory :> bytes64 p` `8` in
 let reg r=prove(vsubst[frame,`frame:armstate->armstate->bool`;r,`c:(armstate,int64)component`]
  `frame (s:armstate) t ==> read (c:(armstate,int64)component) t=read c s`,
   REWRITE_TAC[SOME_FLAGS;MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
   CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC) in
 let s=`s:armstate` and t=`t:armstate` in let inv=mk_forall(s,mk_forall(t,mk_imp(mk_conj(edwards_select_saved_at s,list_mk_comb(frame,[s;t])),edwards_select_saved_at t))) in
 GEN_ALL(prove(mk_imp(`nonoverlapping (sp:int64,224) (bb,16)`,inv),
  REWRITE_TAC[edwards_select_saved] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun r->MP_TAC(reg r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)[`X19`;`X24`] THEN
  MAP_EVERY(fun(_,off)->MP_TAC(INST[edwards_select_offset `sp:int64` off,`p:int64`]lane) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC])edwards_select_slots THEN
  ASM_REWRITE_TAC[]));;
