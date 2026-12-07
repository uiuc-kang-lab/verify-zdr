(* Tie the signed byte read by LDRB to the selector's sign and magnitude. *)
let edwards_digit_negative = new_definition
 `edwards_digit_negative (b:byte) <=> ival b < &0`;;
let edwards_digit_magnitude = new_definition
 `edwards_digit_magnitude (b:byte) = num_of_int(abs(ival b))`;;
let EDWARDS_SIGNED_BYTE_SELECTOR = prove
 (`!b:byte. --(&8)<=ival b /\ ival b<= &8 ==>
   edwards_digit_magnitude b<9 /\ (edwards_digit_negative b ==> 0<edwards_digit_magnitude b) /\
   b=word_zx(edwards_select_signed (edwards_digit_negative b)(edwards_digit_magnitude b))`,
  GEN_TAC THEN
  W(fun (_,goal)->
   let wordcase=vsubst[`word n:byte`,`b:byte`]goal in
   let cases=prove(mk_forall(`n:num`,mk_imp(`n<256`,wordcase)),CONV_TAC EXPAND_CASES_CONV THEN
     REWRITE_TAC[edwards_digit_magnitude;edwards_digit_negative;edwards_select_signed] THEN
     CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC INT_RED_CONV ORELSEC NUM_RED_CONV ORELSEC REWR_CONV NUM_OF_INT_OF_NUM))) in
   MATCH_ACCEPT_TAC(REWRITE_RULE[WORD_VAL](MP(SPEC `val(b:byte)` cases)
     (CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[DIMINDEX_8](ISPEC `b:byte` VAL_BOUND)))))));;
