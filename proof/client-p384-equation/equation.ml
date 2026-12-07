let native_digest_be = new_recursive_definition list_RECURSION
 `(native_digest_be [] = 0) /\
  (native_digest_be (CONS b bs) = b * 256 EXP LENGTH bs + native_digest_be bs)`;;

let NATIVE_BE_BOUND = prove
 (`!bs. ALL (\b. b < 256) bs ==> native_digest_be bs < 256 EXP LENGTH bs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;LENGTH;EXP;native_digest_be;ARITH] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `(h+1) * 256 EXP LENGTH (t:num list)` THEN
  CONJ_TAC THENL [REWRITE_TAC[RIGHT_ADD_DISTRIB;MULT_CLAUSES] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC]);;

let native_two_scalar = new_definition
 `native_two_scalar (E:A group) n G Q e r w =
    group_mul E (group_pow E G ((e*w) MOD n)) (group_pow E Q ((r*w) MOD n))`;;

let EQUATION_FACTOR = prove
 (`!(E:A group) n G Q e r w.
     group_carrier E HAS_SIZE n /\ abelian_group E /\
     G IN group_carrier E /\ Q IN group_carrier E
     ==> native_two_scalar E n G Q e r w =
         group_pow E (group_mul E (group_pow E G e) (group_pow E Q r)) w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE;abelian_group] THEN STRIP_TAC THEN
  UNDISCH_TAC `CARD(group_carrier (E:A group)) = n` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[native_two_scalar;GROUP_POW_MOD_ORDER;GROUP_MUL_POW;GROUP_POW;GROUP_POW_POW]);;

let EQUATION_REMOVE_INVERSE = prove
 (`!(E:A group) n s w K.
    group_carrier E HAS_SIZE n /\ K IN group_carrier E /\ (s*w) MOD n = 1
    ==> group_pow E (group_pow E K s) w = K /\ group_pow E (group_pow E K w) s = K`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_POW] THEN
  SUBGOAL_THEN `group_pow E (K:A) (s*w) = K` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`E:A group`;`K:A`;`s*w:num`] GROUP_POW_MOD_ORDER) THEN
    ASM_SIMP_TAC[GROUP_POW_1] THEN MESON_TAC[];
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]]]);;

let EQUATION_UNIQUE_ROOT = prove
 (`!(E:A group) n G Q e r s w K.
     group_carrier E HAS_SIZE n /\ abelian_group E /\
     G IN group_carrier E /\ Q IN group_carrier E /\ K IN group_carrier E /\
     (s*w) MOD n = 1
     ==> (K = native_two_scalar E n G Q e r w <=>
          group_pow E K s = group_mul E (group_pow E G e) (group_pow E Q r))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EQUATION_FACTOR] THEN
  ABBREV_TAC `target = group_mul E (group_pow E (G:A) e) (group_pow E Q r)` THEN
  SUBGOAL_THEN `target:A IN group_carrier E` ASSUME_TAC THENL
  [EXPAND_TAC "target" THEN ASM_SIMP_TAC[GROUP_MUL;GROUP_POW];ALL_TAC] THEN
  MP_TAC(ISPECL [`E:A group`;`n:num`;`s:num`;`w:num`;`K:A`] EQUATION_REMOVE_INVERSE) THEN
  MP_TAC(ISPECL [`E:A group`;`n:num`;`s:num`;`w:num`;`target:A`] EQUATION_REMOVE_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o AP_TERM `\v:A. group_pow E v w`) THEN BETA_TAC THEN ASM_REWRITE_TAC[]]);;

let EQUATION_SCALAR_INVERSE = prove
 (`!s. 0 < s /\ s < n_384 ==> (s * inverse_mod n_384 s) MOD n_384 = 1`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`n_384`; `s:num`] INVERSE_MOD_RMUL) THEN
  ANTS_TAC THENL [ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC PRIME_COPRIME_LT THEN
                 ASM_REWRITE_TAC[PRIME_N384];
                 REWRITE_TAC[CONG] THEN SIMP_TAC[n_384;MOD_LT;ARITH]]);;

(* This is the totalized ordinary arithmetic path. The actual callback returns
   -1 on affine failure (including infinity), 0 on invalid scalars or mismatch,
   and 1 on equality. *)
let native_affine_compare = new_recursive_definition option_RECURSION
 `(native_affine_compare r NONE = -- &1:int) /\
  (!P:int#int. native_affine_compare r (SOME P) =
      if (num_of_int(FST P)) MOD n_384 = r then &1 else &0)`;;

let NATIVE_AFFINE_WITNESS = prove
 (`!r K. native_affine_compare r K = &1 <=>
     ?x y. K = SOME(x,y) /\ num_of_int x MOD n_384 = r`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM;FORALL_PAIR_THM;native_affine_compare;
    option_DISTINCT;option_INJ;PAIR_EQ;FST;INT_ARITH `~(-- &1:int = &1)`] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_ARITH `~(&0:int = &1)`] THEN
  ASM_MESON_TAC[]);;

let native_equation_status = new_definition
 `native_equation_status (E:((int#int)option)group) G Q digest rb sb =
   let r = native_digest_be rb and s = native_digest_be sb in
   if ~(0 < r /\ r < n_384 /\ 0 < s /\ s < n_384) then &0:int
   else native_affine_compare r
     (native_two_scalar E n_384 G Q (native_digest_be digest) r (inverse_mod n_384 s))`;;

let ECDSA_NATIVE_ACCEPTS_IFF_WITNESS = prove
 (`!E G Q digest rb sb.
    group_carrier E HAS_SIZE n_384 /\ abelian_group E /\
    G IN group_carrier E /\ Q IN group_carrier E ==>
    (native_equation_status E G Q digest rb sb = &1 <=>
     0 < native_digest_be rb /\ native_digest_be rb < n_384 /\
     0 < native_digest_be sb /\ native_digest_be sb < n_384 /\
     ?x y. SOME(x,y) IN group_carrier E /\ (num_of_int x) MOD n_384 = native_digest_be rb /\
       group_pow E (SOME(x,y)) (native_digest_be sb) =
       group_mul E (group_pow E G (native_digest_be digest)) (group_pow E Q (native_digest_be rb)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[native_equation_status;LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `r=native_digest_be rb` THEN ABBREV_TAC `s=native_digest_be sb` THEN
  ABBREV_TAC `e=native_digest_be digest` THEN
  ASM_CASES_TAC `0<r /\ r<n_384 /\ 0<s /\ s<n_384` THENL
  [ALL_TAC;ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC] THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `K=native_two_scalar E n_384 (G:(int#int)option) Q e r (inverse_mod n_384 s)` THEN
  SUBGOAL_THEN `K:(int#int)option IN group_carrier E` ASSUME_TAC THENL
  [EXPAND_TAC "K" THEN REWRITE_TAC[native_two_scalar] THEN ASM_SIMP_TAC[GROUP_MUL;GROUP_POW];ALL_TAC] THEN
  SUBGOAL_THEN `!pt:(int#int)option. pt IN group_carrier E ==>
    (pt = K <=> group_pow E pt s = group_mul E (group_pow E G e) (group_pow E Q r))` ASSUME_TAC THENL
  [EXPAND_TAC "K" THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC EQUATION_UNIQUE_ROOT THEN
   ASM_SIMP_TAC[EQUATION_SCALAR_INVERSE];ALL_TAC] THEN
  REWRITE_TAC[NATIVE_AFFINE_WITNESS] THEN ASM_MESON_TAC[]);;
