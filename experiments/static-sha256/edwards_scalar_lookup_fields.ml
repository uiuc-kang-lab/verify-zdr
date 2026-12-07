(* Convert the selector's eight vector stores and four 64-bit stores to the
   four five-limb fields consumed directly by EdwardsPoint::add. *)
let edwards_scalar_word_fields = new_definition
 `edwards_scalar_word_fields (row:num->int64) =
   ((\i. val(row i)),(\i. val(row(5+i))),(\i. val(row(10+i))),(\i. val(row(15+i))))`;;
let EDWARDS_SCALAR_LOOKUP_FIELDS = prove
 (`!out a s. edwards_select_output out a s ==> edwards_completed_at out (edwards_scalar_word_fields a) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_select_output] THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th->try STRIP_ASSUME_TAC(REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;ARITH](MATCH_MP EDWARDS_VECTOR_HALVES th))
     with Failure _->ALL_TAC) THEN
  ASM_REWRITE_TAC[edwards_scalar_word_fields;edwards_completed_at;DALEK_FIELD51_AT_COMPONENTS;
   WORD_VAL;WORD_ADD_ASSOC_CONSTS;ARITH]);;
let EDWARDS_SCALAR_TABLE_ROW_BOUND = prove
 (`!a b c d. edwards_table_lookup_ok (a,b,c,d) ==> !j. j<20 ==> val(edwards_niels_row (a,b,c,d) j)<2 EXP 53`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_table_lookup_ok] THEN DISCH_THEN(fun bounds->
   MAP_EVERY(fun i->STRIP_ASSUME_TAC(REWRITE_RULE[ARITH](SPEC(mk_small_numeral i)bounds)))(0--4)) THEN
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[edwards_niels_row;VAL_WORD;DIMINDEX_64;ARITH] THEN
  REPEAT CONJ_TAC THEN W(fun (_,w)->let n=lhand(lhand w) in MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC n) THEN REWRITE_TAC[MOD_LE] THEN ASM_ARITH_TAC);;
let EDWARDS_SCALAR_CHOSEN_RANGE = prove
 (`!rows mag. mag<9 /\ (!k i. k<8 /\ i<20 ==> val((rows:num->num->int64) k i)<2 EXP 53) ==>
    !i. i<20 ==> val(edwards_select_chosen rows mag i)<2 EXP 53`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[edwards_select_chosen] THEN ASM_CASES_TAC `mag=0` THENL
   [ASM_REWRITE_TAC[edwards_select_neutral] THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV));
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;
let EDWARDS_SCALAR_SIGNED_RANGE = prove
 (`!row neg. (!i. i<20 ==> val((row:num->int64) i)<2 EXP 53) /\ (!i. i<5 ==> val(row(15+i))<2 EXP 52)
   ==> edwards_table_lookup_ok(edwards_scalar_word_fields(edwards_select_signed_row neg row))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[edwards_scalar_word_fields;edwards_table_lookup_ok] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `neg:bool` THEN ASM_REWRITE_TAC[edwards_select_signed_row] THENL
   [SUBGOAL_THEN `(i:num)+5<20 /\ i<20 /\ 10+i<20 /\ 5+i<10 /\ ~(5+i<5) /\ (5+i)-5=i /\ 10+i<15 /\ ~(10+i<5) /\ ~(10+i<10) /\
     ~(15+i<5) /\ ~(15+i<10) /\ ~(15+i<15) /\ (15+i)-15=i` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64] THEN
    SUBGOAL_THEN `dalek_field51_diff (\i:num. 0) (\i. val((row:num->int64)(15+i))) i<2 EXP 52` ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[dalek_field51_bound](SPECL[`\i:num. 0`;`\i. val((row:num->int64)(15+i))`](el 2(CONJUNCTS DALEK_DIFFERENTIAL_BOUNDS)))) THEN ASM_REWRITE_TAC[ARITH] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `x<2 EXP 52 ==> x<2 EXP 64`]];
    ASM_SIMP_TAC[ARITH_RULE `i<5 ==> i<20 /\ 5+i<20 /\ 10+i<20`]]);;
let EDWARDS_SCALAR_LOOKUP_RANGE = prove
 (`!p mag neg. edwards_table_extended_ok p /\ mag<9 ==>
   edwards_table_lookup_ok(edwards_scalar_word_fields(edwards_select_signed_row neg
     (edwards_select_chosen (\k. edwards_niels_row(edwards_table_rows p k)) mag)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC EDWARDS_SCALAR_SIGNED_RANGE THEN CONJ_TAC THENL
   [MATCH_MP_TAC EDWARDS_SCALAR_CHOSEN_RANGE THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `k:num`(MP(SPEC `p:(num->num)#(num->num)#(num->num)#(num->num)` EDWARDS_TABLE_ROWS_OK)
      (ASSUME `edwards_table_extended_ok p`))) THEN
    MP_TAC(SPEC `edwards_table_rows p k`(REWRITE_RULE[GSYM FORALL_PAIR_THM]EDWARDS_SCALAR_TABLE_ROW_BOUND)) THEN ASM_MESON_TAC[];
    MATCH_MP_TAC EDWARDS_SELECT_CHOSEN_BOUND THEN ASM_SIMP_TAC[EDWARDS_TABLE_SELECTOR_BOUND]]);;
