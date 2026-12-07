(* Project the native 64-window limb computation to arithmetic on Edwards
   projective coordinate residues. Inputs and outputs to each group are kept
   in the same completed/extended representations as the linked routine. *)
let edwards_scalar_projective_double = new_definition
 `edwards_scalar_projective_double (x,y,z,t)=edwards_extend_completed(edwards_completed_double(x,y,z))`;;
let edwards_scalar_projective_doubles = new_recursive_definition num_RECURSION
 `(!p. edwards_scalar_projective_doubles 0 p=p) /\
   (!n p. edwards_scalar_projective_doubles (SUC n) p=edwards_scalar_projective_double(edwards_scalar_projective_doubles n p))`;;
let EDWARDS_SCALAR_PROJECTIVE_DOUBLE_RESIDUES = prove
 (`!q. edwards_table_extended_ok q ==>
  edwards_coordinates(edwards_table_extended_limbs(edwards_scalar_double_extended q))=edwards_scalar_projective_double(edwards_coordinates q)`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_table_extended_ok;edwards_scalar_double_extended;EDWARDS_TABLE_EXTEND_COORDS;
    edwards_coordinates;edwards_scalar_projective_double] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC EDWARDS_COMPLETED_DOUBLE_RESIDUES THEN ASM_SIMP_TAC[]);;
let EDWARDS_SCALAR_PROJECTIVE_DOUBLES_RESIDUES = prove
 (`!n q. edwards_completed_in_range q ==>
  edwards_coordinates(edwards_table_extended_limbs(edwards_scalar_double_limbs n q))=
   edwards_scalar_projective_doubles n (edwards_coordinates(edwards_table_extended_limbs q))`,
  INDUCT_TAC THEN REWRITE_TAC[edwards_scalar_double_limbs;edwards_scalar_projective_doubles] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EDWARDS_SCALAR_PROJECTIVE_DOUBLE_RESIDUES;EDWARDS_TABLE_EXTEND_OK;EDWARDS_SCALAR_WINDOW_DOUBLINGS]);;
let edwards_scalar_projective_windows = new_recursive_definition num_RECURSION
 `(!point digits. edwards_scalar_projective_windows point digits 0 =
     edwards_extend_completed(edwards_completed_add (0,1,1,0) (edwards_scalar_digit_niels point(digits 63)))) /\
   (!point digits n. edwards_scalar_projective_windows point digits (SUC n) =
     edwards_extend_completed(edwards_completed_add
       (edwards_scalar_projective_doubles 4 (edwards_scalar_projective_windows point digits n))
       (edwards_scalar_digit_niels point(digits(62-n)))))`;;
let EDWARDS_SCALAR_IDENTITY_COORDS = prove
 (`edwards_table_extended_ok edwards_scalar_identity /\ edwards_coordinates edwards_scalar_identity=(0,1,1,0)`,
  REWRITE_TAC[edwards_scalar_identity;edwards_table_extended_ok;edwards_coordinates;dalek_field51_residue;dalek_field51_number;
    dalek_field51_value] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[ARITH]);;
let EDWARDS_SCALAR_PROJECTIVE_WINDOWS = prove
 (`!p digits. edwards_table_extended_ok p /\ (!i. i<64 ==> --(&8)<=ival((digits:num->byte)i) /\ ival(digits i)<= &8)
    ==> !n. n<=63 ==> edwards_coordinates(edwards_table_extended_limbs(edwards_scalar_rounds p digits n))=
       edwards_scalar_projective_windows (edwards_coordinates p) digits n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[edwards_scalar_rounds;edwards_scalar_round;edwards_scalar_projective_windows;EDWARDS_TABLE_EXTEND_COORDS] THENL
   [ASM_SIMP_TAC[EDWARDS_TABLE_ADD_COORDS;EDWARDS_SCALAR_ADDEND_RANGE;EDWARDS_SCALAR_IDENTITY_COORDS;EDWARDS_SCALAR_ADDEND_COORDS;ARITH];
    SUBGOAL_THEN `n<=63 /\ 62-n<64` STRIP_ASSUME_TAC THENL[ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `edwards_completed_in_range(edwards_scalar_rounds p digits n)` ASSUME_TAC THENL
     [MP_TAC(SPECL[`p:(num->num)#(num->num)#(num->num)#(num->num)`;`digits:num->byte`] EDWARDS_SCALAR_ROUNDS_RANGE) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASM_SIMP_TAC[EDWARDS_TABLE_ADD_COORDS;EDWARDS_SCALAR_ADDEND_RANGE;EDWARDS_TABLE_EXTEND_OK;EDWARDS_SCALAR_WINDOW_DOUBLINGS;
      EDWARDS_SCALAR_ADDEND_COORDS;EDWARDS_SCALAR_PROJECTIVE_DOUBLES_RESIDUES]]);;
