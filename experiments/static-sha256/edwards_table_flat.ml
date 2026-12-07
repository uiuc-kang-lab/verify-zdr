let edwards_table_prefix = new_definition
 `edwards_table_prefix sp p n s <=> !k. k<n ==>
   edwards_native_table_row (word_add sp (word(16+160*k))) (edwards_table_rows p k) s`;;
let edwards_table_flat = new_definition
 `edwards_table_flat p j=edwards_niels_row (edwards_table_rows p (j DIV 20)) (j MOD 20)`;;
let EDWARDS_TABLE_ROW_WORDS = prove
 (`!ptr q s. edwards_native_table_row ptr q s ==> !n. n<20 ==>
     read(memory :> bytes64(word_add ptr (word(8*n)))) s=edwards_niels_row q n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_native_table_row] THEN DISCH_THEN(fun all->
   MAP_EVERY(fun j->let one=SPEC(mk_small_numeral j)all in let get=MP one(EQT_ELIM(NUM_REDUCE_CONV(lhand(concl one)))) in
    STRIP_ASSUME_TAC(REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;ARITH;WORD_ADD_0](CONV_RULE NUM_REDUCE_CONV(MATCH_MP EDWARDS_VECTOR_HALVES get))))(0--9)) THEN
   CONV_TAC EXPAND_CASES_CONV THEN ASM_REWRITE_TAC[ARITH;WORD_ADD_0]);;
let EDWARDS_TABLE_FLAT = prove
 (`!sp p s. edwards_table_prefix sp p 8 s ==> edwards_copy_words (word_add sp (word 16)) 160 (edwards_table_flat p) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_table_prefix;edwards_copy_words;edwards_table_flat] THEN DISCH_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j DIV 20<8 /\ j MOD 20<20 /\ j=20*(j DIV 20)+j MOD 20` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`j:num`;`20`]DIVISION) THEN ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM(fun h->MP_TAC(MP(SPEC `j MOD 20`(MATCH_MP EDWARDS_TABLE_ROW_WORDS(MP(SPEC `j DIV 20`h)(ASSUME`j DIV 20<8`))))
   (ASSUME`j MOD 20<20`))) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  SUBGOAL_THEN `16+8*j=(16+160*(j DIV 20))+8*(j MOD 20)` SUBST1_TAC THENL[ASM_ARITH_TAC;REWRITE_TAC[]]);;
let EDWARDS_TABLE_PREFIX_STEP = prove
 (`!sp p k s. edwards_table_prefix sp p (k+1) s /\
    edwards_native_table_row (word_add sp (word(16+160*(k+1))))(edwards_table_next p(edwards_table_rows p k)) s
    ==> edwards_table_prefix sp p (k+2) s`,
  REWRITE_TAC[edwards_table_prefix] THEN MAP_EVERY X_GEN_TAC
   [`sp:int64`;`p:(num->num)#(num->num)#(num->num)#(num->num)`;`k:num`;`s:armstate`] THEN
  STRIP_TAC THEN X_GEN_TAC `idx:num` THEN DISCH_TAC THEN ASM_CASES_TAC `idx=k+1` THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ADD1;edwards_table_rows] THEN ASM_REWRITE_TAC[ADD1];
    FIRST_ASSUM(MATCH_MP_TAC o SPEC `idx:num`) THEN ASM_ARITH_TAC]);;
