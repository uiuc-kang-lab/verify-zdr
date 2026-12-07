(* A 48-byte record emitted by the writer supplies the exact peer and tag
   read by the public reader before its first transcript hash. *)
let CANDIDATE_NOISE_READER_WIRE_ENTRY =
  let native=SPEC_ALL CANDIDATE_NOISE_READER_VALID_RECORD_ENTRY in
  let guard,ens=dest_imp(concl native) in let h,a=strip_comb ens in
  let s,b=dest_abs(el 1 a) in
  let wire=SPECL [`packet:int64`;`peer:int256`;`tag:int128`;s] NOISE_HANDSHAKE_WIRE_FIELDS in
  let pre=list_mk_conj(lhs(concl wire)::filter(fun t->not(mem t (conjuncts(rhs(concl wire))))) (conjuncts b)) in
  let goal=mk_imp(guard,list_mk_comb(h,[hd a;mk_abs(s,pre);el 2 a;el 3 a])) in
  GEN_ALL(prove(goal,DISCH_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 a) THEN
    CONJ_TAC THENL [BETA_TAC THEN REWRITE_TAC[NOISE_HANDSHAKE_WIRE_FIELDS] THEN MESON_TAC[];ACCEPT_TAC(MP native (ASSUME guard))]));;
