(* The digit array underlying the machine loop is a pure function of the
   clamped scalar. Only its final byte retains the carry without recentering. *)
let edwards_scalar_digit_array = new_definition
 `edwards_scalar_digit_array (raw:int256) i =
    if i=63 then edwards_scalar_top raw else edwards_recode_digit(edwards_window_value(edwards_scalar_nibble raw)i)`;;
let EDWARDS_SCALAR_DIGIT_ARRAY_MEMORY = prove
 (`!sp raw s. edwards_window_head 0xb47268 (word_add sp (word 1280))(edwards_scalar_nibble raw) 63 s ==>
    !i. i<64 ==> read(memory :> bytes8(word_add sp (word(1280+i)))) s = edwards_scalar_digit_array raw i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_window_head;edwards_scalar_digit_array;edwards_scalar_top;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i=63` THEN
  ASM_SIMP_TAC[ARITH_RULE `i<64 /\ ~(i=63) ==> i<63`]);;
let EDWARDS_SCALAR_DIGIT_ARRAY_RANGE = prove
 (`!raw:int256. val raw<2 EXP 255 ==>
    !i. i<64 ==> --(&8)<=ival(edwards_scalar_digit_array raw i) /\ ival(edwards_scalar_digit_array raw i)<= &8`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[edwards_scalar_digit_array] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[EDWARDS_SCALAR_TOP_DIGIT];ALL_TAC] THEN
  let bounds=CONV_RULE(REDEPTH_CONV ETA_CONV)(MATCH_MP EDWARDS_WINDOW_BOUNDS(SPEC `raw:int256` EDWARDS_SCALAR_NIBBLE_BOUND)) in
  MP_TAC(MATCH_MP EDWARDS_RECODE_SMALL(CONJUNCT2(SPEC `i:num`bounds))) THEN INT_ARITH_TAC);;
