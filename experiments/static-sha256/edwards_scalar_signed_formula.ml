(* A signed table row is the projective multiple or its Edwards inverse.
   Negation sends (X,Y,Z,T) to (-X,Y,Z,-T) in the canonical field. *)
let edwards_extended_neg = new_definition
 `edwards_extended_neg(x:int,y,z,t) = ((--x) rem edwards_add_modulus,y,z,(--t) rem edwards_add_modulus)`;;
let EDWARDS_SIGNED_NIELS_ADD = prove
 (`!d p q neg. edwards_int_coords(edwards_extend_completed
      (edwards_completed_add p (edwards_scalar_niels_sign neg(edwards_niels_coords d q)))) =
     edwards_extended_add4 (&d) (edwards_int_coords p)
      (if neg then edwards_extended_neg(edwards_int_coords q) else edwards_int_coords q)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN BOOL_CASES_TAC `neg:bool` THEN
  REWRITE_TAC[edwards_scalar_niels_sign;edwards_extended_neg;edwards_niels_coords;edwards_extend_completed;edwards_completed_add;
       edwards_int_coords;edwards_extended_add4;LET_DEF;LET_END_DEF;PAIR_EQ] THEN
  REWRITE_TAC[EDWARDS_FIELD_SUB_INT;edwards_add_modulus;GSYM INT_OF_NUM_REM;GSYM INT_OF_NUM_MUL;GSYM INT_OF_NUM_ADD] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING);;
let EDWARDS_SCALAR_ZERO_NIELS = prove
 (`!d. edwards_niels_coords d (0,1,1,0)=(1,1,1,0)`,
  REWRITE_TAC[edwards_niels_coords;dalek_rfc_sub;LET_DEF;LET_END_DEF;MULT_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV);;
let EDWARDS_DIGIT_COORDINATE_ADD = prove
 (`!p base b. edwards_int_coords(edwards_extend_completed(edwards_completed_add p (edwards_scalar_digit_niels base b))) =
    edwards_extended_add4 (&edwards_table_d) (edwards_int_coords p)
      (let q = if edwards_digit_magnitude b=0 then edwards_int_coords(0,1,1,0)
               else edwards_int_coords(edwards_table_multiple base (edwards_digit_magnitude b-1)) in
       if edwards_digit_negative b then edwards_extended_neg q else q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_scalar_digit_niels;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM(SPEC `edwards_table_d` EDWARDS_SCALAR_ZERO_NIELS)];ALL_TAC] THEN
  REWRITE_TAC[EDWARDS_SIGNED_NIELS_ADD]);;
