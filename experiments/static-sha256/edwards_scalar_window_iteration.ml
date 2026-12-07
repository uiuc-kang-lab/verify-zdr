(* The native loop enters its body 63 times and exits with X22 = -1.
   At index n the first n lower signed windows have already been added. *)
let edwards_scalar_loop_state = new_definition
 `edwards_scalar_loop_state sp point digits n s <=>
   edwards_scalar_loop_data sp point digits s /\
   edwards_completed_at (word_add sp (word 1632)) (edwards_scalar_rounds point digits n) s /\
   read PC s=word(0xb47268+(if n<63 then 852 else 1468)) /\
   read X22 s=(if n<63 then word(62-n) else word_sub(word 0)(word 1))`;;
let EDWARDS_SCALAR_BRANCH_INDEX = prove
 (`!i. i<63 ==>
    (if 62-i=0 then 1468 else 852)=(if SUC i<63 then 852 else 1468) /\
    word_sub(word(62-i))(word 1):int64 =
      (if SUC i<63 then word(62-SUC i) else word_sub(word 0)(word 1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `i=62` THEN ASM_REWRITE_TAC[ARITH] THEN
  SUBGOAL_THEN `SUC i<63 /\ ~(62-i=0) /\ 62-i=(62-SUC i)+1` STRIP_ASSUME_TAC THENL[ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;
let EDWARDS_SCALAR_NATIVE_ITERATIONS =
 GEN_ALL(prove(vsubst[edwards_scalar_loop_frame,`fr:armstate->armstate->bool`]
  `(!i. i<63 ==> ensures arm (edwards_scalar_loop_state sp point digits i)
                              (edwards_scalar_loop_state sp point digits (SUC i)) fr)
   ==> ensures arm (edwards_scalar_loop_state sp point digits 0)
                   (edwards_scalar_loop_state sp point digits 63) fr`,
  DISCH_TAC THEN SUBGOAL_THEN(vsubst[edwards_scalar_loop_frame,`fr:armstate->armstate->bool`]
   `!i. i<63 ==> ensures arm (edwards_scalar_loop_state sp point digits 0)
                             (edwards_scalar_loop_state sp point digits (SUC i)) fr`) MP_TAC THENL
    [INDUCT_TAC THEN DISCH_TAC THENL[FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH];ALL_TAC] THEN
     MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC `edwards_scalar_loop_state sp point digits (SUC i)` THEN
     CONJ_TAC THENL[REWRITE_TAC dalek_power_abi THEN MAYCHANGE_IDEMPOT_TAC;ASM_SIMP_TAC[ARITH_RULE `SUC i<63 ==> i<63`]];
     DISCH_THEN(MP_TAC o SPEC `62`) THEN REWRITE_TAC[ARITH]]));;
