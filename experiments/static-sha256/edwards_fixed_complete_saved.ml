(* The projection and return sequence preserve the scalar multiplier's four
   live callee-save registers. Carry their actual values to the outer RET. *)
let CANDIDATE_FIXED_BASE_COMPLETE_SAVED =
 let keep b=
  let f=rand(concl b) in
  let state=`\s:armstate. read X20 s=r20 /\ read X21 s=r21 /\ read X22 s=r22 /\ read X23 s=r23` in
  let regs=map (edwards_copy_read_reg f dalek_power_abi) [`X20`;`X21`;`X22`;`X23`] in
  let stable=prove(vsubst[f,`fr:armstate->armstate->bool`;state,`D:armstate->bool`]
    `!s t:armstate. D s /\ fr s t ==> D t`,BETA_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    MAP_EVERY(fun th->MP_TAC th THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) regs THEN ASM_REWRITE_TAC[]) in
  BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable b)) in
 edwards_fixed_complete keep;;
