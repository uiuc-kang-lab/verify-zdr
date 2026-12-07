(* Each Niels table row exposes the top coordinate in words 15 through 19.
   These are exactly the input bounds of the native signed selector. *)
let EDWARDS_NIELS_ROW_SELECTOR_BOUND = prove
 (`!q. edwards_table_lookup_ok q ==> !i. i<5 ==> val(edwards_niels_row q (15+i))<2 EXP 52`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_table_lookup_ok;edwards_niels_row] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(15+i<5) /\ ~(15+i<10) /\ ~(15+i<15) /\ (15+i)-15=i`;
   VAL_WORD;DIMINDEX_64] THEN STRIP_TAC THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n<2 EXP 52 ==> n<2 EXP 64`]);;
let EDWARDS_TABLE_SELECTOR_BOUND = prove
 (`!p. edwards_table_extended_ok p ==> !k i. k<8 /\ i<5 ==>
    val(edwards_niels_row(edwards_table_rows p k)(15+i))<2 EXP 52`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let rows=MP(SPEC `p:(num->num)#(num->num)#(num->num)#(num->num)`EDWARDS_TABLE_ROWS_OK)
     (ASSUME `edwards_table_extended_ok p`) in
  MATCH_MP_TAC(SPEC `i:num`(MATCH_MP EDWARDS_NIELS_ROW_SELECTOR_BOUND (SPEC `k:num`rows))) THEN ASM_REWRITE_TAC[]);;
