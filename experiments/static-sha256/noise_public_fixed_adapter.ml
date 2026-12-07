(* The same linked fixed-base routine supplies both public-adapter setter calls.
   Its second invocation retires the live private key. *)
let CANDIDATE_PUBLIC_ADAPTER_FROM_FIXED_BASE_RULE =
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
    REWRITE_RULE[NOISE_DH_RFC7748_RECLAMP;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let native=INST [`word_add ms (word 4992):int64`,`sp:int64`;`ms:int64`,`scratch:int64`;`4992`,`depth:num`;
    `word(x25519_rfc7748_value raw (word 9)):int256`,`pub:int256`;
    `word(x25519_rfc7748_value (word 0) (word 9)):int256`,`retired:int256`]
    (SPEC_ALL CANDIDATE_PUBLIC_ADAPTER_FROM_SET) in
  let antecedent,_=dest_imp(concl native) in
  let execution t=let head,_=strip_comb t in is_const head && fst(dest_const head)="ensures" in
  let setters,other=partition execution (conjuncts antecedent) in
  if length setters<>2 then failwith "public adapter must execute two setters" else
  let refine=map(PART_MATCH (snd o dest_imp) CANDIDATE_SNOW_SET_FROM_FIXED_BASE) setters in
  let base=list_mk_conj(itlist (union o conjuncts o fst o dest_imp o concl) refine other) in
  let rec from facts t=if is_conj t then let x,y=dest_conj t in CONJ(from facts x)(from facts y)
    else let fact=find(fun th->aconv(concl th)t) facts in EQ_MP(ALPHA(concl fact)t) fact in
  let facts=CONJUNCTS(ASSUME base) in
  let refined=map(fun t->MP t (from facts (fst(dest_imp(concl t))))) refine in
  let lowered=GEN_ALL(DISCH base(MP native (from (refined@facts) antecedent))) in
  let bound=noise_bind_fixed_images `[(ms:int64,5104);(obj,64);(out,32)]` 3 lowered in
  let n=norm(SPEC_ALL bound) in
  let a,_=dest_imp(concl n) in
  let calls,layout=partition execution(conjuncts a) in
  if length calls<>2 then failwith "public adapter must invoke fixed-base twice" else
  let safety=mk_conj(`aligned 16 (ms:int64)`,dalek_region_layout `[(ms:int64,5104)]` noise_writer_fixed_regions) in
  let guard=list_mk_conj(noise_writer_fixed_base_rule::safety::layout) in
  let rule,other=CONJ_PAIR(ASSUME guard) in let safe,rest=CONJ_PAIR other in
  let supply scalar=let th=norm(SPECL[`ms:int64`;scalar;`word(0xb41bd0+208):int64`] rule) in
    let g=fst(dest_imp(concl th)) in
    let geometry=prove(mk_imp(safety,g),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
      FIRST[(ASM_REWRITE_TAC[] THEN NO_TAC);(ALIGNED_WORD_TAC THEN NO_TAC);NONOVERLAPPING_TAC]) in
    MP th (MP geometry safe) in
  GEN_ALL(DISCH guard(MP n(from(map supply[`dalek_clamped_scalar raw`;`word 0:int256`] @ CONJUNCTS rest) a)));;
