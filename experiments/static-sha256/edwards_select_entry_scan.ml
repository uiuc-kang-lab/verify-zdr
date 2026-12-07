let edwards_select_layout = new_definition
 `edwards_select_layout pc sp bb table <=>
   pc=0xb4653c /\ aligned 16 sp /\ aligned 16 bb /\ word_add bb (word 16):int64=sp /\
   nonoverlapping (sp,224) (bb,16) /\ ALLPAIRS nonoverlapping [(sp,224);(bb,16)]
      [(word pc,628);(word 0xb46528,20);(table,1280);(word 0x200510,16)]`;;
let edwards_select_chosen = new_definition
 `edwards_select_chosen rows mag = if mag=0 then edwards_select_neutral else rows(mag-1)`;;
let EDWARDS_SELECT_EIGHT_VALUE = prove
 (`!rows mag. mag<9 ==> edwards_select_prefix rows mag 8=edwards_select_chosen rows mag`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EDWARDS_SELECT_PREFIX;edwards_select_chosen] THEN
  ASM_CASES_TAC `mag=0` THEN ASM_SIMP_TAC[ARITH;ARITH_RULE `mag<9 /\ ~(mag=0) ==> 0<mag /\ mag<=8`]);;
let CANDIDATE_EDWARDS_SELECT_ENTRY_SCAN =
 let guard=`edwards_select_layout pc sp bb table /\ mag<9 /\ (neg ==> 0<mag)` in
 let guarded th=let t=SPEC_ALL th in let g=fst(dest_imp(concl t)) in MP t(MP(prove(mk_imp(guard,g),
  REWRITE_TAC[edwards_select_layout;edwards_select_scan_layout;ALL;ALLPAIRS] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_ARITH_TAC;NONOVERLAPPING_TAC]))(ASSUME guard)) in
 let start=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(guarded EDWARDS_SELECT_INIT_DATA_STABLE)(guarded CANDIDATE_EDWARDS_SELECT_INIT))) in
 let loop=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(guarded EDWARDS_SELECT_SCAN_SAVED_STABLE)(guarded CANDIDATE_EDWARDS_SCAN_EIGHT))) in
 let h,r=strip_comb(concl loop) and _,q=strip_comb(concl start) in
 let mid=el 2 q in
 let s=`s:armstate` in let post=mk_abs(s,list_mk_conj[
   `read PC s=word(pc+332) /\ read SP s=sp /\ read X29 s=word_add sp (word 128) /\
    edwards_select_accumulator sp (edwards_select_chosen rows mag) s /\
    edwards_select_data pc table rows s`;edwards_select_saved_at s]) in
 let adapt=prove(mk_imp(guard,list_mk_comb(h,[hd r;mid;post;el 3 r])),
   STRIP_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[el 1 r;el 2 r] THEN
   BETA_TAC THEN CONJ_TAC THENL
    [REWRITE_TAC[edwards_select_data;edwards_select_saved;edwards_select_scan_head;edwards_select_scan_keep;
      edwards_select_accumulator;edwards_select_neutral;edwards_select_prefix;ARITH;WORD_ADD_0] THEN
     GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN CONJ_TAC THENL
    [REWRITE_TAC[edwards_select_data;edwards_select_scan_head;edwards_select_scan_keep;ARITH] THEN
     ASM_SIMP_TAC[EDWARDS_SELECT_EIGHT_VALUE];
     ACCEPT_TAC loop]) in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ start(MP adapt(ASSUME guard)))));;
