(* The machine consumes digit 63 first, followed by digits 62 down to zero.
   Four doublings and one signed addition multiply the running coefficient
   by 16 and add the next signed byte. *)
let edwards_scalar_horner = new_recursive_definition num_RECURSION
 `(!digits s. edwards_scalar_horner digits s 0 =
     &(val(read(memory :> bytes8(word_add digits (word 63))) (s:armstate))):int) /\
  (!digits s n. edwards_scalar_horner digits s (SUC n) =
     &16 * edwards_scalar_horner digits s n +
     ival(read(memory :> bytes8(word_add digits (word(62-n)))) s))`;;
let EDWARDS_SCALAR_HORNER_INVARIANT = prove
 (`!digits s n. n<=63 ==>
     edwards_encoded_digits digits s (63-n) + (&16:int) pow (63-n) * edwards_scalar_horner digits s n =
     edwards_encoded_digits digits s 63 + &16 pow 63 * edwards_scalar_horner digits s 0`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[SUB_0];DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP (MATCH_MP(ARITH_RULE `SUC n<=63 ==> n<=63`)(ASSUME `SUC n<=63`)))] THEN
  SUBGOAL_THEN `63-n=SUC(62-n) /\ 63-SUC n=62-n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_REWRITE_TAC[edwards_encoded_digits;edwards_scalar_horner;INT_POW] THEN CONV_TAC INT_RING]);;
let EDWARDS_SCALAR_HORNER_VALUE = prove
 (`!pc digits raw s. edwards_window_head pc digits (edwards_scalar_nibble raw) 63 s ==>
       edwards_scalar_horner digits s 63 = &(val raw)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MP(SPECL[`digits:int64`;`s:armstate`;`63`]EDWARDS_SCALAR_HORNER_INVARIANT)(ARITH_RULE `63<=63`)) THEN
  REWRITE_TAC[ARITH;edwards_encoded_digits;INT_POW;INT_ADD_LID;INT_MUL_LID] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CONJUNCT1 edwards_scalar_horner] THEN
  MATCH_MP_TAC(SPECL[`pc:num`;`digits:int64`;`raw:int256`;`s:armstate`]EDWARDS_READ_SCALAR) THEN ASM_REWRITE_TAC[]);;
