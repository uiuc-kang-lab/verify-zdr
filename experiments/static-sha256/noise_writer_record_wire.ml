(* Observe the externally visible destination as one 48-byte list at the
   original return, in the public key and tag byte order sent on the wire. *)
let CANDIDATE_NOISE_WRITER_RFC7748_WIRE_RETURN =
  let native=SPEC_ALL CANDIDATE_NOISE_WRITER_RFC7748_RECORD in
  let guard,e=dest_imp(concl native) in let head,args=strip_comb e in
  let s,p=dest_abs(el 2 args) in let facts=conjuncts p in
  let observation c=rhs(find(fun t->is_eq t && lhand t=list_mk_icomb "read"[c;s])facts) in
  let pub=observation `memory :> bytes256 dst` and tag=observation `memory :> bytes128(word_add dst (word 32))` in
  let wire=SPECL[`dst:int64`;pub;tag;s] NOISE_HANDSHAKE_WIRE_FIELDS in
  let other=filter(fun t->not(mem t(conjuncts(rhs(concl wire)))))facts in
  let post=mk_abs(s,list_mk_conj(lhs(concl wire)::other)) in
  let goal=mk_imp(guard,list_mk_comb(head,[hd args;el 1 args;post;el 3 args])) in
  GEN_ALL(prove(goal,DISCH_THEN(fun g-> ENSURES_POSTCONDITION_TAC(el 2 args) THEN BETA_TAC THEN
    CONJ_TAC THENL [REWRITE_TAC[NOISE_HANDSHAKE_WIRE_FIELDS] THEN MESON_TAC[];ACCEPT_TAC(MP native g)])));;
