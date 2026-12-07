let field_power = new_definition
 `field_power s e = ((s EXP e) * 2 EXP 384) MOD p_384`;;

let FIELD_POWER_BOUND = prove
 (`!s e. field_power s e < p_384`,
  REWRITE_TAC[field_power; MOD_LT_EQ_LT; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let FIELD_POWER_ONE = prove
 (`!s. field_power s 0 = 2 EXP 384 - p_384`,
  REWRITE_TAC[field_power; EXP; MULT_CLAUSES; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let FIELD_POWER_STEP = prove
 (`!s i j. ((field_power s i * field_power s j) * inverse_mod p_384 (2 EXP 384)) MOD p_384 =
           field_power s (i+j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_power; P384_MONT_PRODUCT; MOD_MULT_RMOD; EXP_ADD; MULT_AC]);;

let FIELD_POWER_DECODE = prove
 (`!s e. (field_power s e * inverse_mod p_384 (2 EXP 384)) MOD p_384 = s EXP e MOD p_384`,
  REPEAT GEN_TAC THEN MP_TAC (SPECL [`s EXP e`;`1`] P384_MONT_PRODUCT) THEN
  REWRITE_TAC[field_power; MULT_CLAUSES]);;

let FIELD_POWER_ZERO = prove
 (`!s e. s < p_384 /\ ~(e = 0) ==> (s EXP e MOD p_384 = 0 <=> s = 0)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[GSYM DIVIDES_MOD] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP PRIME_DIVEXP (CONJ PRIME_P384 th))) THEN
    ASM_SIMP_TAC[DIVIDES_MOD; MOD_LT];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[EXP_ZERO; MOD_0]]);;

let FIELD_POWER_INVERSE = prove
 (`!s. 0 < s /\ s < p_384 ==>
       (field_power s (p_384-2) * inverse_mod p_384 (2 EXP 384)) MOD p_384 = inverse_mod p_384 s`,
  SIMP_TAC[FIELD_POWER_DECODE; P384_FIELD_INVERSE]);;

Hol_lib.check_axioms ();;
List.iter (fun th -> if hyp th <> [] || frees(concl th) <> [] then failwith "open field power theorem"; print_thm th)
  [FIELD_POWER_BOUND; FIELD_POWER_ONE; FIELD_POWER_STEP; FIELD_POWER_DECODE; FIELD_POWER_ZERO; FIELD_POWER_INVERSE];;
print_endline "P384_FIELD_POWER_CLOSED";;
