(* A caller can observe the completed return at an aligned UDF #0 stub.
   The stub is separate from the fixed instruction images and scratch frame. *)
let edwards_public_observer = new_definition
 `edwards_public_observer s <=> read(memory :> bytes(word 0x10000,4)) s=0`;;

let EDWARDS_PUBLIC_OBSERVER_HALTS =
  let udf = prove(`decode (word 0:int32) = NONE`,
    REWRITE_TAC[decode] THEN CONV_TAC (LAND_CONV BITMATCH_SEQ_CONV) THEN REFL_TAC) in
  let width = REWRITE_RULE[DIMINDEX_32] (INST_TYPE [`:32`,`:N`] VAL_BOUND) in
  prove(`!s. read PC s=word 0x10000 /\ edwards_public_observer s ==> ~(?t. arm s t)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[edwards_public_observer] THEN STRIP_TAC THEN
    REWRITE_TAC[arm;arm_decode;DALEK_CODE_AS_MEMORY;LENGTH_BYTELIST_OF_NUM;NUM_OF_BYTELIST_OF_NUM] THEN
    ASM_SIMP_TAC[ARITH_RULE `256 EXP 4=2 EXP 32`;MOD_LT;width] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i:int32=word 0` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC; ASM_MESON_TAC[udf;option_DISTINCT]]);;

(* No step determinism is required. Every terminal state reachable from a
   total-correctness guarantee must satisfy its declared terminal predicate. *)
let EDWARDS_PUBLIC_TERMINAL_RETURNS = prove
 (`!step:A->A->bool. !p. (!v. p v ==> ~(?u. step v u)) ==>
   !s. eventually step p s ==>
     (?t. RTC step s t /\ p t) /\
     (!t. RTC step s t /\ ~(?u. step t u) ==> p t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC eventually_INDUCT THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THENL
     [ASM_MESON_TAC[RTC_REFL];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RTC_CASES_R]) THEN ASM_MESON_TAC[]];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `y:A`) ASSUME_TAC) THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RTC_TRANS_R];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RTC_CASES_R]) THEN ASM_MESON_TAC[]]]);;
