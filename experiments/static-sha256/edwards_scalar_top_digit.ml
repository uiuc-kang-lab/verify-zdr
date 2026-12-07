(* Clamping forces the high nibble below eight, so its single carry produces
   a nonnegative selector byte at the most-significant position. *)
let edwards_scalar_top = new_definition
 `edwards_scalar_top (raw:int256):byte=word(edwards_window_value(edwards_scalar_nibble raw)63)`;;
let EDWARDS_SCALAR_TOP_DIGIT = prove
 (`!raw:int256. val raw<2 EXP 255 ==> --(&8)<=ival(edwards_scalar_top raw) /\ ival(edwards_scalar_top raw)<= &8`,
  GEN_TAC THEN DISCH_TAC THEN
  let all=CONV_RULE(REDEPTH_CONV ETA_CONV)(MATCH_MP EDWARDS_WINDOW_BOUNDS(SPEC `raw:int256` EDWARDS_SCALAR_NIBBLE_BOUND)) in
  ASSUME_TAC(CONJUNCT1(SPEC `63` all)) THEN
  ASSUME_TAC(MP(SPEC `raw:int256` EDWARDS_TOP_NIBBLE)(ASSUME `val(raw:int256)<2 EXP 255`)) THEN
  SUBGOAL_THEN `edwards_window_value(edwards_scalar_nibble raw)63<9` ASSUME_TAC THENL
   [REWRITE_TAC[edwards_window_value] THEN ASM_ARITH_TAC;REWRITE_TAC[edwards_scalar_top] THEN
    ASM_SIMP_TAC[EDWARDS_SMALL_POSITIVE_BYTE] THEN CONJ_TAC THENL
    [MATCH_MP_TAC(INT_ARITH `&0<=(x:int) ==> --(&8)<=x`) THEN REWRITE_TAC[INT_POS];
     REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_ARITH_TAC]]);;
let EDWARDS_SCALAR_TOP_IN_MEMORY = prove
 (`!sp raw s. edwards_window_head 0xb47268 (word_add sp (word 1280))(edwards_scalar_nibble raw) 63 s ==>
    read(memory :> bytes8(word_add sp (word 1343))) s=edwards_scalar_top raw`,
  REWRITE_TAC[edwards_window_head;edwards_scalar_top;WORD_ADD_ASSOC_CONSTS;ARITH] THEN MESON_TAC[]);;
