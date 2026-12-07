(* Relate the same signed table rows and projective recurrence consumed by the
   native multiplier to powers in HOL Light's Edwards25519 group. *)
let edwards_standard_rep = new_definition
 `edwards_standard_rep a p <=> exprojective(integer_mod_ring p_25519) a (edwards_int_coords p)`;;
let EDWARDS_STANDARD_TABLE_MULTIPLE = prove
 (`!a p. a IN group_carrier edwards25519_group /\ edwards_standard_rep a p ==>
    !k. edwards_standard_rep (group_pow edwards25519_group a (SUC k))(edwards_table_multiple p k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_standard_rep] THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[edwards_table_multiple;ARITH_RULE `SUC 0=1`;GROUP_POW_1];
    ONCE_REWRITE_TAC[CONJUNCT2 group_pow] THEN REWRITE_TAC[EDWARDS_TABLE_MULTIPLE_STEP] THEN
    MATCH_MP_TAC EDWARDS_NATIVE_GROUP_ADD THEN ASM_SIMP_TAC[GROUP_POW]]);;
let EDWARDS_STANDARD_DIGIT_INTEGER = prove
 (`!b:byte. ival b = (if edwards_digit_negative b then -- &(edwards_digit_magnitude b) else &(edwards_digit_magnitude b))`,
  GEN_TAC THEN REWRITE_TAC[edwards_digit_negative;edwards_digit_magnitude] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT;INT_ABS_POS] THEN COND_CASES_TAC THEN ASM_INT_ARITH_TAC);;
let EDWARDS_STANDARD_MAGNITUDE = prove
 (`!a base k. a IN group_carrier edwards25519_group /\ edwards_standard_rep a base ==>
     exprojective(integer_mod_ring p_25519) (group_pow edwards25519_group a k)
       (if k=0 then edwards_int_coords(0,1,1,0) else edwards_int_coords(edwards_table_multiple base(k-1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_POW_0;edwards_int_coords;EDWARDS_NATIVE_GROUP_ID] THEN
  MP_TAC(SPECL[`a:int#int`;`base:num#num#num#num`]EDWARDS_STANDARD_TABLE_MULTIPLE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `k-1`) THEN ASM_SIMP_TAC[edwards_standard_rep;ARITH_RULE `~(k=0) ==> SUC(k-1)=k`]);;
let EDWARDS_STANDARD_DIGIT_ADD = prove
 (`!a p b base digit. a IN group_carrier edwards25519_group /\ b IN group_carrier edwards25519_group /\
      edwards_standard_rep a p /\ edwards_standard_rep b base ==>
    edwards_standard_rep(group_mul edwards25519_group a (group_zpow edwards25519_group b (ival digit)))
      (edwards_extend_completed(edwards_completed_add p (edwards_scalar_digit_niels base digit)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[edwards_standard_rep;EDWARDS_DIGIT_COORDINATE_ADD;LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC EDWARDS_NATIVE_GROUP_ADD THEN ASM_SIMP_TAC[GROUP_ZPOW;GSYM edwards_standard_rep] THEN
  MP_TAC(SPECL[`b:int#int`;`base:num#num#num#num`;`edwards_digit_magnitude digit`]EDWARDS_STANDARD_MAGNITUDE) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[EDWARDS_STANDARD_DIGIT_INTEGER] THEN ASM_CASES_TAC `edwards_digit_negative digit` THEN
  ASM_SIMP_TAC[GROUP_ZPOW_NEG;GROUP_NPOW;EDWARDS_NATIVE_GROUP_NEG] THEN MESON_TAC[EDWARDS_NATIVE_GROUP_NEG]);;
let EDWARDS_STANDARD_DOUBLE = prove
 (`!a p. a IN group_carrier edwards25519_group /\ edwards_standard_rep a p ==>
    edwards_standard_rep(group_mul edwards25519_group a a) (edwards_scalar_projective_double p)`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_standard_rep;edwards_scalar_projective_double;EDWARDS_PROJECTIVE_DOUBLE;edwards_int_coords] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC EDWARDS_NATIVE_GROUP_DOUBLE THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let EDWARDS_STANDARD_DOUBLES = prove
 (`!a p. a IN group_carrier edwards25519_group /\ edwards_standard_rep a p ==>
    !n. edwards_standard_rep (group_pow edwards25519_group a (2 EXP n)) (edwards_scalar_projective_doubles n p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[EXP;edwards_scalar_projective_doubles;GROUP_POW_1;ARITH_RULE `2*n=n+n`;GROUP_POW_ADD] THEN
  MATCH_MP_TAC EDWARDS_STANDARD_DOUBLE THEN ASM_SIMP_TAC[GROUP_POW]);;
let EDWARDS_STANDARD_WINDOWS = prove
 (`!a p digits. a IN group_carrier edwards25519_group /\ edwards_standard_rep a p ==>
   !n. edwards_standard_rep (group_zpow edwards25519_group a (edwards_scalar_coefficient digits n))
       (edwards_scalar_projective_windows p digits n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN REWRITE_TAC[edwards_scalar_coefficient;edwards_scalar_projective_windows] THENL
   [MP_TAC(SPECL[`group_id edwards25519_group`;`(0,1,1,0):num#num#num#num`;`a:int#int`;`p:num#num#num#num`;`(digits:num->byte)63`]EDWARDS_STANDARD_DIGIT_ADD) THEN
    SUBGOAL_THEN `edwards_standard_rep (group_id edwards25519_group)(0,1,1,0)` ASSUME_TAC THENL
     [REWRITE_TAC[edwards_standard_rep;edwards_int_coords;EDWARDS_NATIVE_GROUP_ID];ASM_SIMP_TAC[GROUP_ID;GROUP_MUL_LID;GROUP_ZPOW]];ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN MATCH_MP_TAC EDWARDS_STANDARD_DIGIT_ADD THEN ASM_SIMP_TAC[GROUP_ZPOW] THEN
  MP_TAC(SPECL[`group_zpow edwards25519_group a (edwards_scalar_coefficient digits n)`;`edwards_scalar_projective_windows p digits n`]EDWARDS_STANDARD_DOUBLES) THEN
  ASM_SIMP_TAC[GROUP_ZPOW] THEN
  DISCH_THEN(MP_TAC o SPEC `4`) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 EXP 4=16`;GSYM GROUP_NPOW;GSYM GROUP_ZPOW_MUL;INT_MUL_SYM]);;
