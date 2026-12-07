let edwards_select_neutral = new_definition
 `edwards_select_neutral i:int64 = if i=0 \/ i=5 \/ i=10 then word 1 else word 0`;;
let edwards_select_prefix = new_recursive_definition num_RECURSION
 `(edwards_select_prefix rows mag 0 = edwards_select_neutral) /\
  (edwards_select_prefix rows mag (SUC i) = \k:num. if SUC i=mag then (rows:num->num->int64) i k else edwards_select_prefix rows mag i k)`;;
let EDWARDS_SELECT_PREFIX = prove
 (`!i rows mag. edwards_select_prefix rows mag i =
      if 0<mag /\ mag<=i then rows(mag-1) else edwards_select_neutral`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[edwards_select_prefix;FUN_EQ_THM;ARITH_RULE `~(0<m /\ m<=0)`] THEN
  GEN_TAC THEN ASM_CASES_TAC `SUC i=mag` THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[ARITH_RULE `0<SUC i /\ SUC i<=SUC i /\ SUC i-1=i`];
    ASM_CASES_TAC `0<mag /\ mag<=i` THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ARITH_RULE `~(SUC i=m) ==> (m<=SUC i <=> m<=i)`]]);;
let edwards_select_scan_head = new_definition
 `edwards_select_scan_head pc sp table rows neg mag i s <=>
   edwards_select_scan_keep pc sp table rows neg mag s /\
   read PC s=word(pc+if i<8 then 112 else 332) /\ read SP s=sp /\
   read X27 s=word_add table (word(160*i+128)) /\ read X28 s=word(SUC i) /\
   edwards_select_accumulator sp (edwards_select_prefix rows mag i) s`;;
let edwards_select_scan_layout = new_definition
 `edwards_select_scan_layout pc sp bb table <=>
   pc=0xb4653c /\ aligned 16 sp /\ aligned 16 bb /\ word_add bb (word 16):int64=sp /\
   nonoverlapping (sp,128) (bb,16) /\
   ALLPAIRS nonoverlapping [(sp,128);(bb,16)] [(word pc,628);(word 0xb46528,20);(table,1280)]`;;
let CANDIDATE_EDWARDS_SCAN_NEXT =
 let row=`word_add table (word(160*i)):int64` in
 let h=INST[row,`row:int64`;`(rows:num->num->int64) i`,`b:num->int64`;
    `edwards_select_prefix rows mag i`,`a:num->int64`;`SUC i`,`j:num`] (SPEC_ALL CANDIDATE_EDWARDS_SELECT_SCAN_STEP) in
 let stab=SPEC_ALL EDWARDS_SELECT_SCAN_KEEP in
 GEN_ALL(prove(vsubst[edwards_select_step_frame,`frame:armstate->armstate->bool`]
  `edwards_select_scan_layout pc sp bb table /\ mag<9 /\ i<8 ==> ensures arm
   (edwards_select_scan_head pc sp table rows neg mag i) (edwards_select_scan_head pc sp table rows neg mag (SUC i)) frame`,
  REWRITE_TAC[edwards_select_scan_layout] THEN STRIP_TAC THEN
  MP_TAC h THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST[ASM_ARITH_TAC;
     MATCH_MP_TAC(SPEC_ALL EDWARDS_SELECT_TABLE_LAYOUT) THEN ASM_MESON_TAC[]];ALL_TAC] THEN
  DISCH_THEN(fun step->let stable=MP stab(ASSUME(fst(dest_imp(concl stab)))) in
   let leaf=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable step)) in
   let _,args=strip_comb(concl leaf) in MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
   MAP_EVERY EXISTS_TAC[el 1 args;el 2 args] THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[edwards_select_scan_head;edwards_select_scan_keep] THEN GEN_TAC THEN STRIP_TAC THEN
     ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN ASM_MESON_TAC[edwards_select_table];
     REWRITE_TAC[edwards_select_scan_head;edwards_select_prefix] THEN GEN_TAC THEN STRIP_TAC THEN
     RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;ARITH_RULE `160*i+288=160*SUC i+128`;GSYM ADD1]) THEN
     SUBGOAL_THEN `SUC i=8 <=> ~(SUC i<8)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
     ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
     ACCEPT_TAC leaf])));;
let CANDIDATE_EDWARDS_SCAN_EIGHT =
 GEN_ALL(prove(vsubst[edwards_select_step_frame,`frame:armstate->armstate->bool`]
  `edwards_select_scan_layout pc sp bb table /\ mag<9 ==> ensures arm
   (edwards_select_scan_head pc sp table rows neg mag 0) (edwards_select_scan_head pc sp table rows neg mag 8) frame`,
  STRIP_TAC THEN SUBGOAL_THEN(vsubst[edwards_select_step_frame,`frame:armstate->armstate->bool`]
   `!i. i<8 ==> ensures arm (edwards_select_scan_head pc sp table rows neg mag 0)
     (edwards_select_scan_head pc sp table rows neg mag (SUC i)) frame`) MP_TAC THENL
  [INDUCT_TAC THEN DISCH_TAC THENL [MATCH_MP_TAC(SPEC_ALL CANDIDATE_EDWARDS_SCAN_NEXT) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC `edwards_select_scan_head pc sp table rows neg mag (SUC i)` THEN CONJ_TAC THENL
    [REWRITE_TAC[SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN CONJ_TAC THENL
    [ASM_SIMP_TAC[ARITH_RULE `SUC i<8 ==> i<8`];
     MATCH_MP_TAC(SPEC_ALL CANDIDATE_EDWARDS_SCAN_NEXT) THEN ASM_REWRITE_TAC[]];
   DISCH_THEN(MP_TAC o SPEC `7`) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]]));;
