let EDWARDS_TABLE_INITIAL_PREFIX = prove
 (`!sp p s. edwards_niels_copy sp (edwards_niels_row(edwards_niels_limbs p)) s ==> edwards_table_prefix sp p 1 s`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP EDWARDS_INITIALIZED_TABLE_ROWS) THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[edwards_table_prefix;ARITH;edwards_table_rows] THEN
  CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[ARITH;edwards_table_rows]);;
let EDWARDS_TABLE_FINAL_ROWS = prove
 (`!out p s. edwards_copy_words out 160 (edwards_table_flat p) s ==>
   edwards_select_table out (\i. edwards_niels_row(edwards_table_rows p i)) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP EDWARDS_COPIED_TABLE) THEN
  REWRITE_TAC[edwards_select_table] THEN DISCH_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[edwards_select_table_row;edwards_table_flat] THEN
  SIMP_TAC[DIV_MULT_ADD;MOD_MULT_ADD;ARITH;ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES]);;
