(* Row zero is Q and row one is G. Both enter the high-to-low native loop
   after adding zero columns up to the larger length. *)
let native_row_status = new_definition
 `native_row_status E G Q rb sb qds gds =
    let r = native_digest_be rb and s = native_digest_be sb in
    if ~(0 < r /\ r < n_384 /\ 0 < s /\ s < n_384) then &0:int
    else let k = MAX (LENGTH qds) (LENGTH gds) in
      native_affine_compare r
        (group_mul E
          (group_zpow E G (native_high_loop (REVERSE(native_pad k gds)) (&0)))
          (group_zpow E Q (native_high_loop (REVERSE(native_pad k qds)) (&0))))`;;

let NATIVE_ROW_STATUS = prove
 (`!E G Q bs rb sb qds gds.
    let r = native_digest_be rb and s = native_digest_be sb and e = native_digest_be bs in
    (0 < r /\ r < n_384 /\ 0 < s /\ s < n_384 ==>
      let w = s EXP (n_384 - 2) MOD n_384 in
      native_low_value qds = &((r*w) MOD n_384) /\ native_low_value gds = &((e*w) MOD n_384))
    ==> native_row_status E G Q rb sb qds gds = native_equation_status E G Q bs rb sb`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;native_row_status;native_equation_status] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;P384_WNAF_FROM_INFINITY;native_pad;P384_WNAF_PAD_VALUE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_CLAUSES]) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GROUP_NPOW;native_two_scalar] THEN
  ASM_SIMP_TAC[P384_FERMAT_INVERSE] THEN
  ASM_MESON_TAC[P384_FERMAT_INVERSE]);;

let ECDSA_SELECTED_P384 = prove
 (`!Q bs rb sb qds gds.
    let r = native_digest_be rb and s = native_digest_be sb and e = native_digest_be bs in
    LENGTH bs = 48 /\ LENGTH rb = 48 /\ LENGTH sb = 48 /\
    ALL (\b. b < 256) bs /\ ALL (\b. b < 256) rb /\ ALL (\b. b < 256) sb /\
    Q IN group_carrier p384_group /\ ~(Q = NONE) /\
    (0 < r /\ r < n_384 /\ 0 < s /\ s < n_384 ==>
       let w = s EXP (n_384 - 2) MOD n_384 in
       native_low_value qds = &((r*w) MOD n_384) /\ native_low_value gds = &((e*w) MOD n_384))
    ==> e < 2 EXP 384 /\ r < 2 EXP 384 /\ s < 2 EXP 384 /\
        (native_row_status p384_group G_384 Q rb sb qds gds = &1 <=>
         0 < r /\ r < n_384 /\ 0 < s /\ s < n_384 /\
         ?x y. SOME(x,y) IN group_carrier p384_group /\ (num_of_int x) MOD n_384 = r /\
           group_pow p384_group (SOME(x,y)) s =
           group_mul p384_group (group_pow p384_group G_384 e) (group_pow p384_group Q r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!ls:num list. LENGTH ls = 48 /\ ALL (\b. b < 256) ls
                ==> native_digest_be ls < 2 EXP 384` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(SPEC `ls:num list` NATIVE_BE_BOUND) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `native_row_status p384_group G_384 Q rb sb qds gds =
                native_equation_status p384_group G_384 Q bs rb sb` SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] NATIVE_ROW_STATUS) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ECDSA_NATIVE_ACCEPTS_IFF_WITNESS THEN
    ASM_REWRITE_TAC[SIZE_P384_GROUP;ABELIAN_P384_GROUP;GENERATOR_IN_GROUP_CARRIER_384]]);;
