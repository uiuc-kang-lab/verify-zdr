(* The scalar loop converts each completed point to projective coordinates
   before doubling. The fourth step uses the same arithmetic as the first. *)
let edwards_scalar_double_extended = new_definition
 `edwards_scalar_double_extended (x,y,z,t) = edwards_completed_double_limbs (x,y,z)`;;
let edwards_scalar_double_coordinates = new_definition
 `edwards_scalar_double_coordinates (x:int,y,z,t) = edwards_extended_double (x,y,z)`;;
let edwards_scalar_double_limbs = new_recursive_definition num_RECURSION
 `(!p. edwards_scalar_double_limbs 0 p=p) /\
   (!n p. edwards_scalar_double_limbs (SUC n) p=
      edwards_scalar_double_extended(edwards_table_extended_limbs(edwards_scalar_double_limbs n p)))`;;
let edwards_scalar_double_values = new_recursive_definition num_RECURSION
 `(!point. edwards_scalar_double_values 0 point=point) /\
   (!n point. edwards_scalar_double_values (SUC n) point =
      edwards_scalar_double_coordinates(edwards_scalar_double_values n point))`;;
let EDWARDS_SCALAR_DOUBLE_FIELD_STEP =
 let convert=prove(`!q. edwards_coordinates(edwards_table_extended_limbs q)=edwards_extend_completed(edwards_coordinates q)`,
  REWRITE_TAC[FORALL_PAIR_THM;EDWARDS_TABLE_EXTENDED_VALUE]) in
 prove(`!q. edwards_table_extended_ok q ==>
     edwards_completed_in_range(edwards_scalar_double_extended q) /\
     edwards_int_coords(edwards_coordinates(edwards_table_extended_limbs(edwards_scalar_double_extended q))) =
        edwards_scalar_double_coordinates(edwards_int_coords(edwards_coordinates q))`,
   REWRITE_TAC[FORALL_PAIR_THM;edwards_table_extended_ok;edwards_scalar_double_extended] THEN
   MAP_EVERY X_GEN_TAC [`x:num->num`;`y:num->num`;`z:num->num`;`t:num->num`] THEN DISCH_TAC THEN
   SUBGOAL_THEN `!i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 52 /\ z i<2 EXP 52` ASSUME_TAC THENL
    [ASM_SIMP_TAC[];ASM_SIMP_TAC[EDWARDS_COMPLETED_DOUBLE_RANGES;convert;EDWARDS_COMPLETED_DOUBLE_RESIDUES;
      EDWARDS_PROJECTIVE_DOUBLE;edwards_coordinates;edwards_int_coords;edwards_scalar_double_coordinates]]);;
let EDWARDS_SCALAR_WINDOW_DOUBLINGS = prove
 (`!n p. edwards_completed_in_range p ==>
   edwards_completed_in_range(edwards_scalar_double_limbs n p) /\
   edwards_int_coords(edwards_coordinates(edwards_table_extended_limbs(edwards_scalar_double_limbs n p))) =
     edwards_scalar_double_values n (edwards_int_coords(edwards_coordinates(edwards_table_extended_limbs p)))`,
  INDUCT_TAC THEN REWRITE_TAC[edwards_scalar_double_limbs;edwards_scalar_double_values] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun h->let ind=MP(SPEC `p:(num->num)#(num->num)#(num->num)#(num->num)`h)(ASSUME `edwards_completed_in_range p`) in
    ASSUME_TAC(CONJUNCT2 ind) THEN MP_TAC(MATCH_MP EDWARDS_SCALAR_DOUBLE_FIELD_STEP(MATCH_MP EDWARDS_TABLE_EXTEND_OK(CONJUNCT1 ind)))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;
