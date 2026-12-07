(* The checker loads the pinned HOL Light pocklington library and reconstructs
   its published PRIME_N384 certificate before compiling this article. *)
let P384_FERMAT_INVERSE = prove
 (`!s. 0 < s /\ s < n_384
       ==> s EXP (n_384 - 2) MOD n_384 = inverse_mod n_384 s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(s,n_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[PRIME_N384]; ALL_TAC] THEN
  SUBGOAL_THEN `(s * s EXP (n_384 - 2) == 1) (mod n_384)` ASSUME_TAC THENL
   [SUBGOAL_THEN `s * s EXP (n_384 - 2) = s EXP (n_384 - 1)` SUBST1_TAC THENL
     [SUBGOAL_THEN `n_384 - 1 = SUC(n_384 - 2)` SUBST1_TAC THENL
       [REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[EXP]];
      ASM_SIMP_TAC[FERMAT_LITTLE_PRIME; PRIME_N384]];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INVERSE_MOD_UNIQUE THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(s * s EXP (n_384 - 2) == 1) (mod n_384)` THEN
      REWRITE_TAC[CONG; MOD_MULT_RMOD];
      MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[MOD_LT_EQ] THEN
      REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV]]);;

Hol_lib.check_axioms ();;
if hyp P384_FERMAT_INVERSE <> [] || frees (concl P384_FERMAT_INVERSE) <> [] then failwith "unexpected hypotheses";;
print_endline "P384_ORDER_INVERSE_CLOSED";;
print_thm P384_FERMAT_INVERSE;;
