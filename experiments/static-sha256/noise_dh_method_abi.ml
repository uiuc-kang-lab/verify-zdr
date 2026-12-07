(* The adapter still needs its receiver, setter address and frame pointer
   after the variable-base multiplication. Retain the raw wrapper's restored
   callee-saved registers across Snow's output copy and return. *)
let NOISE_SNOW_DH_RETURN_WITH_BANK =
  let guard,run=dest_imp(concl(SPEC_ALL CANDIDATE_SNOW_DH_COMPLETE_RETURN)) in
  let bank=mk_abs(`s:armstate`,list_mk_conj(map (fun i->parse_term(Printf.sprintf "read X%d s=r%d" i i)) (21--28))) in
  let stable=vsubst[bank,`bank:armstate->bool`;rand run,`action:armstate->armstate->bool`]
    `!s t:armstate. bank s /\ action s t ==> bank t` in
  let carried=prove(stable,BETA_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[SOME_FLAGS;MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT CONJ_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN ASM_REWRITE_TAC[]) in
  GEN_ALL(DISCH guard (BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT
    (CONJ carried (MP(SPEC_ALL CANDIDATE_SNOW_DH_COMPLETE_RETURN)(ASSUME guard))))));;

let CANDIDATE_SNOW_DH_RFC7748_ABI =
  noise_dh_join_entry (noise_dh_raw_return_with NOISE_SNOW_DH_RETURN_WITH_BANK CANDIDATE_X25519_RFC7748);;
