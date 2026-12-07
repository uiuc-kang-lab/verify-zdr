let edwards_table_extended_ok = new_definition
 `edwards_table_extended_ok (x,y,z,t) <=> !i. i<5 ==> x i<2 EXP 52 /\ y i<2 EXP 52 /\ z i<2 EXP 52 /\ t i<2 EXP 52`;;
let edwards_table_lookup_ok = new_definition
 `edwards_table_lookup_ok (a,b,c,d) <=> !i. i<5 ==> a i<2 EXP 53 /\ b i<2 EXP 53 /\ c i<2 EXP 53 /\ d i<2 EXP 52`;;
let EDWARDS_TABLE_NIELS_OK = prove
 (`!q. edwards_table_extended_ok q ==> edwards_table_lookup_ok(edwards_niels_limbs q)`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_table_extended_ok;edwards_table_lookup_ok;edwards_niels_limbs] THEN
  MAP_EVERY X_GEN_TAC [`x:num->num`;`y:num->num`;`z:num->num`;`t:num->num`] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP EDWARDS_TABLE_NIELS_RANGES) THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_ARITH_TAC);;
let EDWARDS_TABLE_EXTEND_OK = prove
 (`!q. edwards_completed_in_range q ==> edwards_table_extended_ok(edwards_table_extended_limbs q)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`a:num->num`;`b:num->num`;`c:num->num`;`d:num->num`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP EDWARDS_TABLE_COMPLETED_BOUNDS) THEN REWRITE_TAC[edwards_table_extended_limbs;LET_DEF;LET_END_DEF;edwards_table_extended_ok] THEN
  MATCH_ACCEPT_TAC(SPECL[`a:num->num`;`b:num->num`;`c:num->num`;`d:num->num`]EDWARDS_TABLE_EXTENDED_RANGES));;
let EDWARDS_TABLE_ADD_OK = prove
 (`!p q. edwards_table_extended_ok p /\ edwards_table_lookup_ok q ==> edwards_completed_in_range(edwards_completed_add_limbs p q)`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_table_extended_ok;edwards_table_lookup_ok] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC EDWARDS_COMPLETED_ADD_RANGES THEN GEN_TAC THEN DISCH_TAC THEN
  EVERY_ASSUM(fun h->try MP_TAC(SPEC `i:num`h) with Failure _->ALL_TAC) THEN ASM_ARITH_TAC);;
let EDWARDS_TABLE_NEXT_OK = prove
 (`!p q. edwards_table_extended_ok p /\ edwards_table_lookup_ok q ==> edwards_table_lookup_ok(edwards_table_next p q)`,
  REWRITE_TAC[edwards_table_next] THEN MESON_TAC[EDWARDS_TABLE_ADD_OK;EDWARDS_TABLE_EXTEND_OK;EDWARDS_TABLE_NIELS_OK]);;
let edwards_table_rows = new_recursive_definition num_RECURSION
 `(edwards_table_rows p 0=edwards_niels_limbs p) /\
  (edwards_table_rows p (SUC k)=edwards_table_next p (edwards_table_rows p k))`;;
let EDWARDS_TABLE_ROWS_OK = prove
 (`!p. edwards_table_extended_ok p ==> !k. edwards_table_lookup_ok(edwards_table_rows p k)`,
  REPEAT STRIP_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THEN ASM_SIMP_TAC[edwards_table_rows;EDWARDS_TABLE_NIELS_OK;EDWARDS_TABLE_NEXT_OK]);;
let EDWARDS_TABLE_NIELS_COORDS = prove
 (`!p. edwards_table_extended_ok p ==> edwards_coordinates(edwards_niels_limbs p)=edwards_niels_coords edwards_table_d(edwards_coordinates p)`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_table_extended_ok] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC EDWARDS_TABLE_NIELS_FORMULA THEN
  ASM_MESON_TAC[]);;
let EDWARDS_TABLE_ADD_COORDS = prove
 (`!p q. edwards_table_extended_ok p /\ edwards_table_lookup_ok q ==>
  edwards_coordinates(edwards_completed_add_limbs p q)=edwards_completed_add (edwards_coordinates p) (edwards_coordinates q)`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_table_extended_ok;edwards_table_lookup_ok] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EDWARDS_COMPLETED_ADD_RESIDUES THEN GEN_TAC THEN DISCH_TAC THEN
  EVERY_ASSUM(fun h->try MP_TAC(SPEC `i:num`h) with Failure _->ALL_TAC) THEN ASM_ARITH_TAC);;
let EDWARDS_TABLE_EXTEND_COORDS = prove
 (`!q. edwards_coordinates(edwards_table_extended_limbs q)=edwards_extend_completed(edwards_coordinates q)`,
  REWRITE_TAC[FORALL_PAIR_THM;EDWARDS_TABLE_EXTENDED_VALUE]);;
let EDWARDS_TABLE_NEXT_COORDS = prove
 (`!p q. edwards_table_extended_ok p /\ edwards_table_lookup_ok q ==>
  edwards_coordinates(edwards_table_next p q)=edwards_niels_coords edwards_table_d
    (edwards_extend_completed(edwards_completed_add (edwards_coordinates p) (edwards_coordinates q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[edwards_table_next] THEN
  ASM_SIMP_TAC[EDWARDS_TABLE_NIELS_COORDS;EDWARDS_TABLE_EXTEND_OK;EDWARDS_TABLE_ADD_OK;EDWARDS_TABLE_ADD_COORDS;
    EDWARDS_TABLE_EXTEND_COORDS]);;
