let EDWARDS_NIBBLE_VALUE = prove
 (`!raw i. edwards_scalar_nibble raw i = val raw DIV (16 EXP i) MOD 16`,
  REWRITE_TAC[edwards_scalar_nibble;VAL_WORD_SUBWORD;DIMINDEX_8;ARITH_RULE `MIN 4 8=4`;EXP_MULT;ARITH]);;
let EDWARDS_UNSIGNED_RAW = prove
 (`!raw i. edwards_unsigned_prefix (edwards_scalar_nibble raw) i = &(val raw MOD 16 EXP i):int`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[edwards_unsigned_prefix;EDWARDS_NIBBLE_VALUE;EXP;MOD_1;
    INT_OF_NUM_POW;INT_OF_NUM_MUL;INT_OF_NUM_ADD;INT_OF_NUM_EQ] THEN
  MP_TAC(SPECL [`val(raw:int256)`;`16 EXP i`;`16`] MOD_MULT_MOD) THEN REWRITE_TAC[MULT_AC;ADD_AC] THEN MESON_TAC[]);;
let EDWARDS_SIGNED_RAW = prove
 (`!raw. edwards_signed_prefix (edwards_scalar_nibble raw) 63 +
       (&16:int) pow 63 * &(edwards_window_value (edwards_scalar_nibble raw) 63) = &(val raw)`,
  GEN_TAC THEN MP_TAC(SPEC `edwards_scalar_nibble raw` EDWARDS_WINDOW_SCALAR) THEN
  SIMP_TAC[EDWARDS_SCALAR_NIBBLE_BOUND;EDWARDS_UNSIGNED_RAW;MOD_LT;
           ARITH_RULE `16 EXP 64=2 EXP 256`;REWRITE_RULE[DIMINDEX_256](ISPEC `raw:int256` VAL_BOUND)]);;
let edwards_encoded_digits = new_recursive_definition num_RECURSION
 `(!digits s. edwards_encoded_digits digits s 0 = &0:int) /\
  (!digits s i. edwards_encoded_digits digits s (SUC i) = edwards_encoded_digits digits s i +
            (&16:int) pow i * ival(read(memory :> bytes8(word_add digits (word i))) (s:armstate)))`;;
let EDWARDS_READ_PREFIX = prove
 (`!a digits s n. (!i. i<n ==> read(memory :> bytes8(word_add digits (word i))) s =
                    edwards_recode_digit(edwards_window_value a i)) ==>
       edwards_encoded_digits digits s n = edwards_signed_prefix a n`,
  REPEAT GEN_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[edwards_encoded_digits;edwards_signed_prefix];DISCH_TAC THEN
    ASM_SIMP_TAC[edwards_encoded_digits;edwards_signed_prefix;LT] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `i<n ==> i<SUC n`]]);;
let EDWARDS_READ_SCALAR = prove
 (`!pc digits raw s. edwards_window_head pc digits (edwards_scalar_nibble raw) 63 s ==>
     edwards_encoded_digits digits s 63 + (&16:int) pow 63 * &(val(read(memory :> bytes8(word_add digits (word 63))) s)) =
       &(val raw)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_window_head] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `edwards_encoded_digits digits s 63 = edwards_signed_prefix (edwards_scalar_nibble raw) 63` SUBST1_TAC THENL
   [MATCH_MP_TAC EDWARDS_READ_PREFIX THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `edwards_window_value (edwards_scalar_nibble raw) 63 < 256` ASSUME_TAC THENL
   [MP_TAC(SPEC `63` (MP(SPEC `edwards_scalar_nibble raw` EDWARDS_WINDOW_BOUNDS)
      (SPEC `raw:int256` EDWARDS_SCALAR_NIBBLE_BOUND))) THEN ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_8;ARITH_RULE `2 EXP 8=256`;MOD_LT;EDWARDS_SIGNED_RAW]);;
