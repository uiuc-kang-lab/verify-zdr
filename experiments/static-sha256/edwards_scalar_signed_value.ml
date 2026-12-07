(* Decode the physical twenty-word lookup result as the signed projective
   Niels multiple chosen by the recoded digit. *)
let edwards_scalar_niels_sign = new_definition
 `edwards_scalar_niels_sign neg (a,b,c,d) = if neg then (b,a,c,dalek_rfc_sub 0 d) else (a,b,c,d)`;;
let EDWARDS_SCALAR_NIELS_ROW_COORDS = prove
 (`!q. edwards_table_lookup_ok q ==> edwards_select_coordinates(edwards_niels_row q)=edwards_coordinates q`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_table_lookup_ok;edwards_coordinates;edwards_select_coordinates;edwards_select_coordinate] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC EDWARDS_SELECT_RESIDUE_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_SIMP_TAC[edwards_niels_row;VAL_WORD;DIMINDEX_64;ARITH_RULE
   `i<5 ==> 0+i=i /\ 5+i<10 /\ ~(5+i<5) /\ (5+i)-5=i /\ ~(10+i<5) /\ ~(10+i<10) /\ 10+i<15 /\ (10+i)-10=i /\
       ~(15+i<5) /\ ~(15+i<10) /\ ~(15+i<15) /\ (15+i)-15=i`] THEN
  STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;
let EDWARDS_SCALAR_NEUTRAL_COORDS = prove
 (`edwards_select_coordinates edwards_select_neutral = (1,1,1,0)`,
  REWRITE_TAC[edwards_select_coordinates;edwards_select_coordinate;edwards_select_neutral;dalek_field51_residue;
   dalek_field51_number;dalek_field51_value] THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)));;
let EDWARDS_SCALAR_SIGN_COORDS = prove
 (`!neg r. (!i. i<5 ==> val((r:num->int64)(15+i))<2 EXP 52) ==>
     edwards_select_coordinates(edwards_select_signed_row neg r)=edwards_scalar_niels_sign neg(edwards_select_coordinates r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS_SELECT_SIGNED_RESIDUES] THEN
  REWRITE_TAC[edwards_select_coordinates;edwards_scalar_niels_sign]);;
let edwards_scalar_digit_niels = new_definition
 `edwards_scalar_digit_niels point b =
    edwards_scalar_niels_sign (edwards_digit_negative b)
     (if edwards_digit_magnitude b=0 then (1,1,1,0) else edwards_niels_coords edwards_table_d
       (edwards_table_multiple point(edwards_digit_magnitude b-1)))`;;
let EDWARDS_SCALAR_ADDEND_COORDS = prove
 (`!p b. edwards_table_extended_ok p /\ --(&8)<=ival(b:byte) /\ ival b<= &8 ==>
   edwards_coordinates(edwards_scalar_addend p b)=edwards_scalar_digit_niels(edwards_coordinates p)b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `edwards_digit_magnitude (b:byte)<9` ASSUME_TAC THENL
   [MP_TAC(SPEC `b:byte`EDWARDS_SIGNED_BYTE_SELECTOR) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[edwards_scalar_addend;EDWARDS_SCALAR_WORD_COORDINATES;edwards_scalar_digit_niels] THEN
  ASM_SIMP_TAC[EDWARDS_SCALAR_SIGN_COORDS;EDWARDS_SELECT_CHOSEN_BOUND;EDWARDS_TABLE_SELECTOR_BOUND] THEN
  REWRITE_TAC[edwards_select_chosen] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[EDWARDS_SCALAR_NEUTRAL_COORDS;EDWARDS_SCALAR_NIELS_ROW_COORDS;EDWARDS_TABLE_ROWS_OK;EDWARDS_TABLE_MULTIPLES]);;
