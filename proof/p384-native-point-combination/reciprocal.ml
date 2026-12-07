(* Both upstream modules export inverse_mod. The Verus status proof uses its
   bounded Bezout witness. Recover the latter for the actual two primes. *)
let NATIVE_BEZOUT = prove
 (`!n s. prime n /\ 0<s /\ s<n
      ==> let w=inverse_mod n s in
          0<w /\ w<n /\ (?k:num. s*w=1+k*n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(n,s)` ASSUME_TAC THENL
    [ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1<n` ASSUME_TAC THENL [MATCH_MP_TAC(ARITH_RULE `2<=n ==> 1<n`) THEN MATCH_MP_TAC PRIME_GE_2 THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LT_NZ] THEN MATCH_MP_TAC INVERSE_MOD_NONZERO THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[INVERSE_MOD_BOUND] THEN ASM_ARITH_TAC;
    EXISTS_TAC `(s * inverse_mod n s) DIV n` THEN
    MP_TAC(SPECL [`s*inverse_mod n s`;`n:num`] DIVISION) THEN
    MP_TAC(SPECL [`n:num`;`s:num`] INVERSE_MOD_RMUL) THEN
    ASM_SIMP_TAC[CONG;MOD_LT;ARITH_RULE `1<n ==> ~(n=0)`] THEN ARITH_TAC]);;
print_endline "NATIVE_PRIME_INVERSE_INTERFACE_PROVED";;
let NATIVE_P384_BOTH_RECIPROCALS = prove
 (`!s. (0<s /\ s<n_384 ==> let w=inverse_mod n_384 s in
        0<w /\ w<n_384 /\ (?k:num. s*w=1+k*n_384)) /\
       (0<s /\ s<p_384 ==> let w=inverse_mod p_384 s in
        0<w /\ w<p_384 /\ (?k:num. s*w=1+k*p_384))`,
  GEN_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC(SPECL [`n_384`;`s:num`] NATIVE_BEZOUT) THEN ASM_REWRITE_TAC[PRIME_N384];
    MATCH_MP_TAC(SPECL [`p_384`;`s:num`] NATIVE_BEZOUT) THEN ASM_REWRITE_TAC[PRIME_P384]]);;
Hol_lib.check_axioms ();;
if hyp NATIVE_P384_BOTH_RECIPROCALS <> [] || frees(concl NATIVE_P384_BOTH_RECIPROCALS) <> []
then failwith "open inverse specialization";;
print_endline "BEGIN NATIVE_BOTH_RECIPROCALS";;
print_endline(string_of_term(concl NATIVE_P384_BOTH_RECIPROCALS));;
print_endline "END";;
