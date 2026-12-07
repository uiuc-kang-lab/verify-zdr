(* This is the signed integer coefficient consumed by the group recurrence,
   independent of a machine state for the digit array. *)
let edwards_scalar_coefficient = new_recursive_definition num_RECURSION
 `(!digits. edwards_scalar_coefficient digits 0 = ival((digits:num->byte)63)) /\
  (!digits n. edwards_scalar_coefficient digits (SUC n) =
     (&16:int)*edwards_scalar_coefficient digits n + ival(digits(62-n)))`;;
let EDWARDS_DIGIT_TOP_INTEGER = prove
 (`!raw. ival(edwards_scalar_digit_array raw 63) = &(edwards_window_value(edwards_scalar_nibble raw)63)`,
  GEN_TAC THEN REWRITE_TAC[edwards_scalar_digit_array;edwards_scalar_top] THEN
  MATCH_MP_TAC(prove(`!n. n<17 ==> ival(word n:byte)= &n`,CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC INT_RED_CONV)))) THEN
  MATCH_ACCEPT_TAC(CONJUNCT2(SPEC `63`(CONV_RULE(REDEPTH_CONV ETA_CONV)
     (MATCH_MP EDWARDS_WINDOW_BOUNDS(SPEC `raw:int256`EDWARDS_SCALAR_NIBBLE_BOUND))))));;
let EDWARDS_SCALAR_COEFFICIENT_INVARIANT = prove
 (`!raw n. n<=63 ==>
   edwards_signed_prefix(edwards_scalar_nibble raw)(63-n) +
      (&16:int) pow (63-n)*edwards_scalar_coefficient(edwards_scalar_digit_array raw)n = &(val raw)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[SUB_0;edwards_scalar_coefficient;EDWARDS_DIGIT_TOP_INTEGER;EDWARDS_SIGNED_RAW];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP(MATCH_MP(ARITH_RULE `SUC n<=63 ==> n<=63`)(ASSUME `SUC n<=63`)))] THEN
  SUBGOAL_THEN `63-n=SUC(62-n) /\ 63-SUC n=62-n /\ ~(62-n=63)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[edwards_signed_prefix;edwards_scalar_coefficient;edwards_scalar_digit_array;INT_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC INT_RING);;
let EDWARDS_SCALAR_SIGNED_COEFFICIENT = prove
 (`!raw. edwards_scalar_coefficient(edwards_scalar_digit_array raw)63 = &(val raw)`,
  GEN_TAC THEN MATCH_ACCEPT_TAC(REWRITE_RULE[ARITH;edwards_signed_prefix;INT_POW;INT_ADD_LID;INT_MUL_LID]
   (SPECL[`raw:int256`;`63`]EDWARDS_SCALAR_COEFFICIENT_INVARIANT)));;
