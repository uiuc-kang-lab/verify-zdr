(* A native column visits the public-key row, then the generator row.
   A zero or exhausted digit leaves the empty flag untouched. A first
   nonzero digit performs the copy and one blinding call, then clears it. *)
let first_use_count = new_recursive_definition list_RECURSION
 `(!empty. first_use_count [] empty = 0) /\
  (!p ps empty. first_use_count (CONS p ps) empty =
    (if empty /\ ~(FST (p:int#int) = &0) then 1 else 0) +
    (if empty /\ FST p = &0 /\ ~(SND p = &0) then 1 else 0) +
    first_use_count ps (empty /\ FST p = &0 /\ SND p = &0))`;;

let FIRST_USE_COUNT = prove
 (`!ps empty. first_use_count ps empty =
   if empty /\ ~(ALL (\p:int#int. FST p = &0 /\ SND p = &0) ps) then 1 else 0`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[first_use_count;ALL] THEN
  GEN_TAC THEN ASM_CASES_TAC `empty:bool` THEN
  ASM_CASES_TAC `FST(h:int#int) = &0` THEN
  ASM_CASES_TAC `SND(h:int#int) = &0` THEN ASM_REWRITE_TAC[ADD_CLAUSES]);;

let ZERO_DIGITS_VALUE = prove
 (`!q. ALL (\d:int. d = &0) q ==> native_low_value q = &0`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL;native_low_value;INT_MUL_RZERO;INT_ADD_LID]);;

let ALL_REVERSED_CALLS = prove
 (`!(P:A->bool) l. ALL P (REVERSE l) <=> ALL P l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[REVERSE;ALL;ALL_APPEND] THEN MESON_TAC[]);;

let ZERO_FIRST_ROW = prove
 (`!ps. ALL (\p:int#int. FST p = &0 /\ SND p = &0) ps ==> ALL (\d:int. d = &0) (MAP FST ps)`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[MAP;ALL]);;

let FIRST_USE_VALID_Q = prove
 (`!q g. ~(native_low_value q = &0) ==>
    let height = MAX (LENGTH q) (LENGTH g) in
    first_use_count (REVERSE(ZIP (native_pad height q) (native_pad height g))) T = 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;FIRST_USE_COUNT;ALL_REVERSED_CALLS] THEN
  DISCH_TAC THEN ABBREV_TAC `n = MAX (LENGTH(q:int list)) (LENGTH(g:int list))` THEN
  SUBGOAL_THEN `LENGTH(native_pad n q) = LENGTH(native_pad n g)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[native_pad;LENGTH_APPEND;LENGTH_REPLICATE] THEN ARITH_TAC;ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `ZIP (native_pad n q) (native_pad n g): (int#int)list` ZERO_FIRST_ROW) THEN
  ASM_SIMP_TAC[MAP_FST_ZIP] THEN REWRITE_TAC[native_pad;ALL_APPEND] THEN
  ASM_MESON_TAC[ZERO_DIGITS_VALUE]);;

let VALID_Q_SCALAR = prove
 (`!n r s w. 0 < r /\ r < n /\ (s*w) MOD n = 1 ==> ~((r*w) MOD n = 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 < n` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(NUMBER_RULE `(s*w == 1) (mod n) /\ (r*w == 0) (mod n) ==> (r == 0) (mod n)`) THEN
  ASM_SIMP_TAC[CONG;MOD_0;MOD_LT] THEN ASM_ARITH_TAC);;

let FINITE_ODD_TABLE_POINT = prove
 (`!(E:A group) n P d. group_carrier E HAS_SIZE n /\ prime n /\ 15 < n /\
   P IN group_carrier E /\ ~(P = group_id E) /\ 0 < d /\ d <= 15
   ==> ~(group_pow E P d = group_id E)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_element_order (E:A group) P = n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME] THEN
    ASM_MESON_TAC[GROUP_POW_GROUP_ORDER];ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`;`d:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let ONE_NORMALIZED_Z_WIDTH = prove
 (`2 EXP 128 <= 2 EXP 384 MOD p_384 /\ 2 EXP 384 MOD p_384 < 2 EXP 192`,
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let FIRST_USE_CRYPTOVERIFY = prove
 (`!q g n r s w. 0 < r /\ r < n /\ (s*w) MOD n = 1 /\ native_low_value q = &((r*w) MOD n)
   ==> let height = MAX (LENGTH q) (LENGTH g) in
       first_use_count (REVERSE(ZIP (native_pad height q) (native_pad height g))) T = 1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FIRST_USE_VALID_Q THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[VALID_Q_SCALAR]);;

List.iter (fun th -> if hyp th <> [] || frees(concl th) <> [] then failwith "open caller theorem")
 [FIRST_USE_COUNT;ZERO_DIGITS_VALUE;FIRST_USE_VALID_Q;VALID_Q_SCALAR;FINITE_ODD_TABLE_POINT;ONE_NORMALIZED_Z_WIDTH;FIRST_USE_CRYPTOVERIFY];;
Hol_lib.check_axioms ();; print_endline "P384_PUBLIC_FIRST_USE_CLOSED";;
