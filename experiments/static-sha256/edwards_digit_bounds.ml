(* The top carry stays within the native signed table selector's +8 case
   because clamping clears bit 255 of the scalar. *)
let EDWARDS_TOP_NIBBLE = prove
 (`!raw:int256. val raw < 2 EXP 255 ==> edwards_scalar_nibble raw 63 < 8`,
  REWRITE_TAC[edwards_scalar_nibble;VAL_WORD_SUBWORD;DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN ASM_ARITH_TAC);;
let EDWARDS_SMALL_POSITIVE_BYTE = prove
 (`!n. n<9 ==> ival(word n:byte)= &n`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC INT_RED_CONV)));;
let EDWARDS_CLAMPED_DIGIT_BOUNDS = prove
 (`!pc digits raw s. val raw < 2 EXP 255 /\
      edwards_window_head pc digits (edwards_scalar_nibble raw) 63 s ==>
      !i. i<64 ==> --(&8)<=ival(read(memory :> bytes8(word_add digits (word i))) s) /\
                  ival(read(memory :> bytes8(word_add digits (word i))) s)<= &8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_window_head] THEN STRIP_TAC THEN
  MP_TAC(CONV_RULE(REDEPTH_CONV ETA_CONV)(MATCH_MP EDWARDS_WINDOW_BOUNDS(SPEC `raw:int256` EDWARDS_SCALAR_NIBBLE_BOUND))) THEN DISCH_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `i=63` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `edwards_window_value (edwards_scalar_nibble raw) 63 < 9` ASSUME_TAC THENL
    [MP_TAC(CONJUNCT1(SPEC `63` (ASSUME `!i. edwards_window_carry (edwards_scalar_nibble raw) i<=1 /\
                             edwards_window_value (edwards_scalar_nibble raw) i<17`))) THEN
     MP_TAC(MP(SPEC `raw:int256` EDWARDS_TOP_NIBBLE)(ASSUME `val(raw:int256)<2 EXP 255`)) THEN
     REWRITE_TAC[edwards_window_value] THEN ARITH_TAC;
     ASM_SIMP_TAC[EDWARDS_SMALL_POSITIVE_BYTE] THEN CONJ_TAC THENL
      [MATCH_MP_TAC(INT_ARITH `&0<=(a:int) ==> --(&8)<=a`) THEN REWRITE_TAC[INT_POS];
       REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_ARITH_TAC]];
    SUBGOAL_THEN `i<63` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MP_TAC(SPEC `edwards_window_value(edwards_scalar_nibble raw) i` EDWARDS_RECODE_SMALL) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC]);;
let CANDIDATE_EDWARDS_SIGNED_DIGIT_BOUNDS =
 let instance=SPEC_ALL CANDIDATE_EDWARDS_SIGNED_SCALAR in
 let guard,en=dest_imp(concl instance) in let step,args=strip_comb en in
 let s,old=dest_abs(el 2 args) and d=`word_add sp (word 1280):int64` in
 let bound=SPECL[`pc:num`;d;`raw:int256`;s] EDWARDS_CLAMPED_DIGIT_BOUNDS in
 let post=mk_abs(s,mk_conj(old,snd(dest_imp(concl bound)))) in
 GEN_ALL(prove(mk_imp(mk_conj(guard,`val(raw:int256)<2 EXP 255`),
   list_mk_comb(step,[hd args;el 1 args;post;el 3 args])),
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
   EXISTS_TAC(el 2 args) THEN BETA_TAC THEN CONJ_TAC THENL
    [X_GEN_TAC s THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC bound THEN ASM_REWRITE_TAC[];
     MATCH_MP_TAC instance THEN ASM_REWRITE_TAC[]]));;
