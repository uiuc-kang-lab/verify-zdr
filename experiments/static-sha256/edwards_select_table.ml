(* The loop sees the same eight rows after each black-box call and scan step.
   The precondition separates the two mutable stack regions from the whole
   table, allowing every row and every limb to be arbitrary. *)
let edwards_select_table = new_definition
 `edwards_select_table table rows s <=>
    !k. k<8 ==> edwards_select_table_row (word_add table (word(160*k))) (rows k) s`;;
let edwards_select_scan_keep = new_definition
 `edwards_select_scan_keep pc sp table rows neg mag s <=>
    aligned_bytes_loaded s (word pc) candidate_edwards_select_mc /\ edwards_select_choice_code s /\
    edwards_select_table table rows s /\ read X29 s=word_add sp (word 128) /\
    read X25 s=word_zx(edwards_select_sign neg) /\
    read X26 s=word_zx(word_add(edwards_select_sign neg)(edwards_select_signed neg mag))`;;
let edwards_scan_writes=`[(sp:int64,128);(bb:int64,16)]`;;
let edwards_scan_targets=`[(word pc:int64,628);(word 0xb46528,20);(table:int64,1280)]`;;
let EDWARDS_SELECT_ROW_STABLE =
 let lane=dalek_framed_read edwards_select_step_frame [SOME_FLAGS] edwards_scan_writes `memory :> bytes64 p` `8`
 and pair=dalek_framed_read edwards_select_step_frame [SOME_FLAGS] edwards_scan_writes `memory :> bytes128 p` `16` in
 let stay th j=MP_TAC(INST[edwards_select_offset `row:int64` (8*j),`p:int64`]th) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 GEN_ALL(prove(mk_imp(dalek_region_layout edwards_scan_writes `[(row:int64,160)]`,
   vsubst[edwards_select_step_frame,`frame:armstate->armstate->bool`]
    `!s t. edwards_select_table_row row b s /\ frame s t ==> edwards_select_table_row row b t`),
   REWRITE_TAC[ALL;ALLPAIRS;edwards_select_table_row] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   MAP_EVERY(stay pair)(map fst edwards_row_chunks) THEN MAP_EVERY(stay lane)(map fst edwards_row_scalars) THEN ASM_REWRITE_TAC[]));;
let EDWARDS_SELECT_TABLE_LAYOUT = GEN_ALL(prove(mk_imp(mk_conj(dalek_region_layout edwards_scan_writes edwards_scan_targets,`k<8`),
 dalek_region_layout edwards_scan_writes `[(word pc:int64,628);(word 0xb46528,20);(word_add table (word(160*k)),160)]`),
 REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN NONOVERLAPPING_TAC));;
let EDWARDS_SELECT_SCAN_KEEP =
 let reg name=let r=mk_const(name,[]) in
   prove(vsubst[r,`c:(armstate,int64)component`;edwards_select_step_frame,`frame:armstate->armstate->bool`]
    `frame (s:armstate) t ==> read (c:(armstate,int64)component) t=read c s`,
    REWRITE_TAC[SOME_FLAGS;MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC) in
 let image=dalek_framed_read edwards_select_step_frame [SOME_FLAGS] edwards_scan_writes `memory :> bytes(p:int64,628)` `628` in
 let size=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_edwards_select_mc) in
 GEN_ALL(prove(mk_imp(dalek_region_layout edwards_scan_writes edwards_scan_targets,
   vsubst[edwards_select_step_frame,`frame:armstate->armstate->bool`]
    `!s t. edwards_select_scan_keep pc sp table rows neg mag s /\ frame s t ==> edwards_select_scan_keep pc sp table rows neg mag t`),
  REWRITE_TAC[edwards_select_scan_keep;ALL;ALLPAIRS;DALEK_CODE_AS_MEMORY;size] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun th->MP_TAC th THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC)
    (INST[`word pc:int64`,`p:int64`]image::map reg ["X25";"X26";"X29"]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL EDWARDS_SCAN_CODE_STABLE) THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN ASM_MESON_TAC[];
    REWRITE_TAC[edwards_select_table] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(INST[`word_add table (word(160*k)):int64`,`row:int64`;`(rows:num->num->int64) k`,`b:num->int64`](SPEC_ALL EDWARDS_SELECT_ROW_STABLE)) THEN
    ANTS_TAC THENL [MP_TAC(SPEC_ALL EDWARDS_SELECT_TABLE_LAYOUT) THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN MESON_TAC[];
      DISCH_THEN(MP_TAC o SPECL[`s:armstate`;`t:armstate`]) THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_ACCEPT_TAC o SPEC `k:num` o REWRITE_RULE[edwards_select_table]) ORELSE ASM_MESON_TAC[edwards_select_table]]]));;
