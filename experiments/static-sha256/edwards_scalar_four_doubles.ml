(* Each of these four calls has its own actual return PC. All calls share the
   same completed-point and scratch buffers and preserve the caller context. *)
let CANDIDATE_EDWARDS_SCALAR_FOUR_DOUBLES =
 GEN_ALL(prove(vsubst[edwards_scalar_double_frame,`fr:armstate->armstate->bool`]
  `edwards_scalar_double_layout sp deep /\ edwards_completed_in_range p ==>
    ensures arm (edwards_scalar_double_state sp p 0)
      (edwards_scalar_double_state sp (edwards_scalar_double_limbs 4 p) 4) fr`,
  STRIP_TAC THEN SUBGOAL_THEN(vsubst[edwards_scalar_double_frame,`fr:armstate->armstate->bool`]
   `!i. i<4 ==> ensures arm (edwards_scalar_double_state sp p 0)
       (edwards_scalar_double_state sp (edwards_scalar_double_limbs (SUC i) p) (SUC i)) fr`) MP_TAC THENL
   [INDUCT_TAC THEN DISCH_TAC THENL
     [REWRITE_TAC[edwards_scalar_double_limbs] THEN MATCH_MP_TAC(SPEC_ALL CANDIDATE_EDWARDS_SCALAR_DOUBLE_LANE) THEN ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC
      `edwards_scalar_double_state sp (edwards_scalar_double_limbs (SUC i) p) (SUC i)` THEN
    CONJ_TAC THENL [REWRITE_TAC dalek_power_abi THEN MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `SUC i<4 ==> i<4`];
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o LAND_CONV) [edwards_scalar_double_limbs] THEN
      MATCH_MP_TAC(SPEC_ALL CANDIDATE_EDWARDS_SCALAR_DOUBLE_LANE) THEN ASM_SIMP_TAC[EDWARDS_SCALAR_WINDOW_DOUBLINGS]];
    DISCH_THEN(MP_TAC o SPEC `3`) THEN REWRITE_TAC[ARITH]]));;
