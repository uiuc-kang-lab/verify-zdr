(* Rows are written as ten 128-bit vector stores. The next group call takes
   the same data as four consecutive radix-51 field elements. *)
let edwards_native_table_row = new_definition
 `edwards_native_table_row ptr q s <=> !j. j<10 ==>
    read(memory :> bytes128(word_add ptr (word(16*j)))) s =
    word_join (edwards_niels_row q (2*j+1)) (edwards_niels_row q (2*j))`;;
let EDWARDS_NATIVE_TABLE_FIELDS = prove
 (`!ptr a b c d s. edwards_native_table_row ptr (a,b,c,d) s ==> edwards_completed_at ptr (a,b,c,d) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_native_table_row] THEN DISCH_THEN(fun all->
   MAP_EVERY(fun j->let one=SPEC(mk_small_numeral j)all in
    let get=MP one(EQT_ELIM(NUM_REDUCE_CONV(lhand(concl one)))) in
    let halves=MATCH_MP EDWARDS_VECTOR_HALVES get in
    STRIP_ASSUME_TAC(REWRITE_RULE[edwards_niels_row;WORD_ADD_0;WORD_ADD_ASSOC_CONSTS;ARITH](CONV_RULE NUM_REDUCE_CONV halves)))(0--9)) THEN
  ASM_REWRITE_TAC[edwards_completed_at;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH]);;
let EDWARDS_INITIALIZED_TABLE_ROWS = prove
 (`!sp q s. edwards_niels_copy sp (edwards_niels_row q) s ==> !k. k<8 ==>
   edwards_native_table_row (word_add sp (word(16+160*k))) q s`,
  REWRITE_TAC[edwards_niels_copy;edwards_native_table_row] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC]);;
