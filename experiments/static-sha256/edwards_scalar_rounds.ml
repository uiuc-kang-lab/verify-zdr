(* These are the completed-point values at the native counter branch.
   A lower window performs four doublings followed by one signed addition. *)
let edwards_scalar_addend = new_definition
 `edwards_scalar_addend p b = edwards_scalar_word_fields(edwards_select_signed_row (edwards_digit_negative b)
    (edwards_select_chosen (\k. edwards_niels_row(edwards_table_rows p k))(edwards_digit_magnitude b)))`;;
let edwards_scalar_round = new_definition
 `edwards_scalar_round p b q = edwards_completed_add_limbs
    (edwards_table_extended_limbs(edwards_scalar_double_limbs 4 q))(edwards_scalar_addend p b)`;;
let edwards_scalar_rounds = new_recursive_definition num_RECURSION
 `(!p digits. edwards_scalar_rounds p digits 0 = edwards_completed_add_limbs edwards_scalar_identity (edwards_scalar_addend p (digits 63))) /\
   (!p digits n. edwards_scalar_rounds p digits (SUC n)=edwards_scalar_round p (digits(62-n)) (edwards_scalar_rounds p digits n))`;;
let EDWARDS_SCALAR_ADDEND_RANGE = prove
 (`!p b. edwards_table_extended_ok p /\ --(&8)<=ival(b:byte) /\ ival b<= &8 ==> edwards_table_lookup_ok(edwards_scalar_addend p b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_scalar_addend] THEN STRIP_TAC THEN MATCH_MP_TAC EDWARDS_SCALAR_LOOKUP_RANGE THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `b:byte` EDWARDS_SIGNED_BYTE_SELECTOR) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let EDWARDS_SCALAR_ROUND_RANGE = prove
 (`!p b q. edwards_table_extended_ok p /\ --(&8)<=ival(b:byte) /\ ival b<= &8 /\ edwards_completed_in_range q
           ==> edwards_completed_in_range(edwards_scalar_round p b q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_scalar_round] THEN STRIP_TAC THEN MATCH_MP_TAC EDWARDS_TABLE_ADD_OK THEN
  CONJ_TAC THENL[MATCH_MP_TAC EDWARDS_TABLE_EXTEND_OK THEN MATCH_ACCEPT_TAC(CONJUNCT1(MP(SPECL[`4`;`q:(num->num)#(num->num)#(num->num)#(num->num)`]
    EDWARDS_SCALAR_WINDOW_DOUBLINGS)(ASSUME `edwards_completed_in_range q`)));MATCH_MP_TAC EDWARDS_SCALAR_ADDEND_RANGE THEN ASM_REWRITE_TAC[]]);;
let EDWARDS_SCALAR_ROUNDS_RANGE = prove
 (`!p digits. edwards_table_extended_ok p /\ (!i. i<64 ==> --(&8)<=ival((digits:num->byte) i) /\ ival(digits i)<= &8)
   ==> !n. n<=63 ==> edwards_completed_in_range(edwards_scalar_rounds p digits n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN REWRITE_TAC[edwards_scalar_rounds] THENL
   [DISCH_TAC THEN MATCH_MP_TAC EDWARDS_TABLE_ADD_OK THEN CONJ_TAC THENL
     [REWRITE_TAC[edwards_scalar_identity;edwards_table_extended_ok] THEN GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[ARITH];
      MATCH_MP_TAC EDWARDS_SCALAR_ADDEND_RANGE THEN ASM_SIMP_TAC[ARITH]];
    DISCH_TAC THEN MATCH_MP_TAC EDWARDS_SCALAR_ROUND_RANGE THEN ASM_SIMP_TAC[ARITH_RULE `SUC n<=63 ==> n<=63`;ARITH_RULE `62-n<64`]]);;
let EDWARDS_SCALAR_WORD_COORDINATES = prove
 (`!r. edwards_coordinates(edwards_scalar_word_fields r)=edwards_select_coordinates r`,
  REWRITE_TAC[edwards_coordinates;edwards_scalar_word_fields;edwards_select_coordinates;edwards_select_coordinate;ADD_CLAUSES]);;
