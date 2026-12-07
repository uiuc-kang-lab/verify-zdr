(* The canonical unsigned representative of x^3 - 3x + b in F_p. *)
let sec1_rhs = new_definition
 `sec1_rhs x = num_of_int(((&x:int) pow 3 - &3 * &x + &b_384) rem &p_384)`;;

let sec1_pair = new_definition
 `sec1_pair x y <=> x < p_384 /\ y < p_384 /\ y EXP 2 MOD p_384 = sec1_rhs x`;;

let SEC1_P384_CONSTANTS = prove
 (`0 < p_384 /\ ~(p_384 = 0) /\ ODD p_384 /\ p_384 < 256 EXP 48 /\
    (2 * ((p_384 + 1) DIV 4)) * 2 = (p_384 - 1) + 2`,
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let SEC1_UNSIGNED_REM = prove
 (`!z:int. (&(num_of_int(z rem &p_384)):int) = z rem &p_384`,
  SIMP_TAC[INT_OF_NUM_OF_INT;INT_REM_POS;INT_OF_NUM_EQ;SEC1_P384_CONSTANTS]);;

let SEC1_NUM_EQ_REM = prove
 (`!u z. u = num_of_int(z rem &p_384) <=> &u = z rem &p_384`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM INT_OF_NUM_EQ] THEN
  REWRITE_TAC[SEC1_UNSIGNED_REM]);;

let SEC1_CURVE = prove
 (`!x y. sec1_pair x y <=> SOME(&x,&y) IN group_carrier p384_group`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sec1_pair;P384_GROUP;IN;weierstrass_curve;
    IN_INTEGER_MOD_RING_CARRIER;INTEGER_MOD_RING_CLAUSES;INTEGER_MOD_RING_POW] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_POW;GSYM INT_OF_NUM_REM;INT_POS;INT_OF_NUM_LT;sec1_rhs] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT;INT_REM_POS;INT_OF_NUM_EQ;SEC1_P384_CONSTANTS] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_ARITH `x - &3*y+z:int = x + ((-- &3) * y + z)`] THEN
  REWRITE_TAC[SEC1_NUM_EQ_REM;INT_OF_NUM_REM;INT_OF_NUM_POW]);;

(* Fermat at the actual prime proves completeness of the p=3 mod 4
   exponent: if a has a canonical square root, this candidate also squares to a. *)
let sec1_candidate = new_definition
 `sec1_candidate a = a EXP ((p_384+1) DIV 4) MOD p_384`;;

let SEC1_SQRT_COMPLETE = prove
 (`!a y. y < p_384 /\ y EXP 2 MOD p_384 = a
          ==> (sec1_candidate a) EXP 2 MOD p_384 = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[sec1_candidate;MOD_EXP_MOD;GSYM EXP_MULT;SEC1_P384_CONSTANTS] THEN
  ASM_CASES_TAC `y = 0` THENL
   [ASM_REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPECL [`y:num`;`p_384`] FERMAT_LITTLE_PRIME) THEN
    ASM_SIMP_TAC[PRIME_P384;PRIME_COPRIME_LT;LT_NZ] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP CONG_MULT (CONJ th (SPECL [`y EXP 2`;`p_384`] CONG_REFL)))) THEN
    REWRITE_TAC[MULT_CLAUSES;CONG;EXP_ADD]]);;

let sec1_opposite = new_definition
 `sec1_opposite y = if y = 0 then 0 else p_384-y`;;

let SEC1_OPPOSITE = prove
 (`!y. y < p_384 ==> (ring_neg (integer_mod_ring p_384) (&y) = &(sec1_opposite y))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING;INT_REM_LNEG;INT_OF_NUM_REM;MOD_LT;INT_ABS_NUM;
               INT_OF_NUM_EQ;sec1_opposite;GSYM INT_OF_NUM_SUB;LT_IMP_LE] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[INT_OF_NUM_SUB;LT_IMP_LE]);;

let SEC1_SQUARE_CLASS = prove
 (`!u v. u < p_384 /\ v < p_384 ==>
      (u EXP 2 MOD p_384 = v EXP 2 MOD p_384 <=> u = v \/ u = sec1_opposite v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p_384`;`&u:int`;`&v:int`] INTEGRAL_DOMAIN_SQUARE_EQ) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;FIELD_INTEGER_MOD_RING;PRIME_P384;
     IN_INTEGER_MOD_RING_CARRIER;INT_POS;INT_OF_NUM_LT;SEC1_P384_CONSTANTS;SEC1_OPPOSITE;
     INTEGER_MOD_RING_POW;INT_OF_NUM_POW;INT_OF_NUM_REM;INT_OF_NUM_EQ]);;

let SEC1_OPPOSITE_PARITY = prove
 (`!v. 0 < v /\ v < p_384 ==> (ODD (sec1_opposite v) <=> ~ODD v)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `v=0` THENL
  [ASM_ARITH_TAC;ASM_REWRITE_TAC[sec1_opposite;ODD_SUB;SEC1_P384_CONSTANTS]]);;

let sec1_select = new_definition
 `sec1_select a odd =
    let v = sec1_candidate a in if (ODD v <=> odd) then v else sec1_opposite v`;;

let SEC1_SELECT_ROOT = prove
 (`!y a. y < p_384 /\ y EXP 2 MOD p_384 = a
          ==> sec1_select a (ODD y) = y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sec1_select;LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `v = sec1_candidate a` THEN
  SUBGOAL_THEN `v < p_384` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[sec1_candidate;MOD_LT_EQ;SEC1_P384_CONSTANTS];ALL_TAC] THEN
  SUBGOAL_THEN `v EXP 2 MOD p_384 = a` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MATCH_MP_TAC SEC1_SQRT_COMPLETE THEN EXISTS_TAC `y:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`y:num`;`v:num`] SEC1_SQUARE_CLASS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `v = 0` THEN ASM_REWRITE_TAC[sec1_opposite;ODD] THEN
  MP_TAC(SPEC `v:num` SEC1_OPPOSITE_PARITY) THEN
  ASM_SIMP_TAC[LT_NZ;sec1_opposite] THEN CONV_TAC TAUT);;

let SEC1_COMPRESSED_UNIQUE = prove
 (`!x y v. sec1_pair x y /\ sec1_pair x v /\ (ODD y <=> ODD v) ==> y = v`,
  REWRITE_TAC[sec1_pair] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`y:num`;`sec1_rhs x`] SEC1_SELECT_ROOT) THEN
  MP_TAC(SPECL [`v:num`;`sec1_rhs x`] SEC1_SELECT_ROOT) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let SEC1_SQRT_GUARD = prove
 (`!a odd. let c = sec1_candidate a in
    (c EXP 2 MOD p_384 = a /\ (~(c=0) \/ ~odd) <=>
     ?y. y < p_384 /\ y EXP 2 MOD p_384 = a /\ (ODD y <=> odd))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `c = sec1_candidate a` THEN
  SUBGOAL_THEN `c < p_384` ASSUME_TAC THENL
  [EXPAND_TAC "c" THEN REWRITE_TAC[sec1_candidate;MOD_LT_EQ;SEC1_P384_CONSTANTS];ALL_TAC] THEN
  EQ_TAC THENL
  [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
   ASM_CASES_TAC `ODD c <=> odd` THENL [EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   SUBGOAL_THEN `0<c` ASSUME_TAC THENL [ASM_MESON_TAC[LT_NZ;ODD];ALL_TAC] THEN
   EXISTS_TAC `sec1_opposite c` THEN
   SUBGOAL_THEN `sec1_opposite c < p_384` ASSUME_TAC THENL
    [ASM_SIMP_TAC[sec1_opposite;LT_NZ] THEN ASM_ARITH_TAC;ALL_TAC] THEN
   MP_TAC(SPECL [`sec1_opposite c`;`c:num`] SEC1_SQUARE_CLASS) THEN
   MP_TAC(SPEC `c:num` SEC1_OPPOSITE_PARITY) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
   DISCH_THEN(X_CHOOSE_THEN `y:num` STRIP_ASSUME_TAC) THEN
   SUBGOAL_THEN `c EXP 2 MOD p_384 = a` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC SEC1_SQRT_COMPLETE THEN EXISTS_TAC `y:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `c=0` THEN ASM_REWRITE_TAC[] THEN
   MP_TAC(SPECL [`y:num`;`c:num`] SEC1_SQUARE_CLASS) THEN
   ASM_MESON_TAC[sec1_opposite;ODD]]);;

let sec1_expand = new_definition
 `sec1_expand x odd =
    let a=sec1_rhs x in let c=sec1_candidate a in
    if x<p_384 /\ c EXP 2 MOD p_384 = a /\ (~(c=0) \/ ~odd)
    then SOME(x,sec1_select a odd) else NONE`;;

let SEC1_SELECTED_ROOT_IFF = prove
 (`!a odd v.
    ((?y. y < p_384 /\ y EXP 2 MOD p_384 = a /\ (ODD y <=> odd)) /\
      sec1_select a odd = v <=>
     v < p_384 /\ v EXP 2 MOD p_384 = a /\ (ODD v <=> odd))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:num` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    MP_TAC(SPECL [`y:num`;`a:num`] SEC1_SELECT_ROOT) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN CONJ_TAC THENL [EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL [`v:num`;`a:num`] SEC1_SELECT_ROOT) THEN ASM_REWRITE_TAC[]]);;

let SEC1_EXPAND = prove
 (`!x odd u v. sec1_expand x odd = SOME(u,v) <=>
      x=u /\ (ODD v <=> odd) /\ sec1_pair u v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sec1_expand;LET_DEF;LET_END_DEF] THEN
  REWRITE_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] SEC1_SQRT_GUARD] THEN
  ASM_CASES_TAC `u:num = x` THENL
   [FIRST_X_ASSUM SUBST1_TAC;
    COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ] THEN ASM_MESON_TAC[]] THEN
  MP_TAC(SPECL [`sec1_rhs x`;`odd:bool`;`v:num`] SEC1_SELECTED_ROOT_IFF) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ;option_DISTINCT;PAIR_EQ;sec1_pair] THEN
  ASM_MESON_TAC[]);;

let SEC1_NATIVE_SELECTED_Y = prove
 (`!a odd. let c = sec1_candidate a in
    (~(c=0) \/ ~odd) ==> sec1_select a odd = if (ODD c <=> odd) then c else p_384-c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sec1_select;sec1_opposite;LET_DEF;LET_END_DEF] THEN
  ASM_CASES_TAC `sec1_candidate a=0` THEN ASM_REWRITE_TAC[ODD] THEN
  BOOL_CASES_TAC `odd:bool` THEN REWRITE_TAC[ODD]);;

let SEC1_CURVE_HAS_NO_ZERO_Y = prove
 (`!x. ~sec1_pair x 0`,
  GEN_TAC THEN REWRITE_TAC[sec1_pair;ARITH;MOD_0;sec1_rhs] THEN
  MP_TAC(SPEC `&x:int` NO_ROOTS_P384) THEN
  REWRITE_TAC[GSYM INT_REM_EQ;INT_REM_ZERO] THEN
  REWRITE_TAC[SEC1_NUM_EQ_REM] THEN MESON_TAC[]);;
