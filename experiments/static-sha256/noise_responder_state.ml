(* From the return of public-key generation to the original caller's RET. *)
let CANDIDATE_RESPONDER_INITIAL_STATE =
  let hashes=SPEC_ALL CANDIDATE_RESPONDER_INITIAL_HASHES in
  let final=INST [`0xb080e0`,`pc:num`;`word_add ms (word 528):int64`,`sp:int64`;
    `noise_nk_protocol_name:int256`,`ck:int256`;
    `noise_handshake_public_hash (noise_handshake_public_hash noise_nk_protocol_name bind) pub`,`digest:int256`]
    (SPEC_ALL CANDIDATE_RESPONDER_INITIAL_RETURN) in
  let a,_=dest_imp(concl hashes) and b,_=dest_imp(concl final) in
  let frame=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [memory :> bytes(ms,1072);memory :> bytes(obj,105);memory :> bytes(out,401)]` in
  let guard=mk_conj(a,b) in
  let first,last=CONJ_PAIR(ASSUME guard) in
  let norm th=CONV_RULE(DEPTH_CONV NUM_RED_CONV)(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] th) in
  let first=norm(MP hashes first) and last=norm(MP final last) in
  let before=el 2(snd(strip_comb(concl first))) and needed=el 1(snd(strip_comb(concl last))) in
  let state=`s:armstate` in
  let sufficient=prove(mk_forall(state,mk_imp(mk_comb(before,state),mk_comb(needed,state))),
    GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let last=MATCH_MP ENSURES_PRECONDITION_THM (CONJ sufficient last) in
  let run=MATCH_MP ENSURES_TRANS (CONJ first last) in
  let frame_rule=prove(list_mk_icomb "subsumed" [rand(concl run);frame],
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
      MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC) in
  GEN_ALL(DISCH guard(MATCH_MP ENSURES_FRAME_SUBSUMED (CONJ frame_rule run)));;
