let client_writer_edwards_point scalar =
 vsubst[scalar,`scalar:int256`] `word(edwards_montgomery_u (dalek_field51_number(FST(SND(edwards_fixed_result_fields scalar))))
     (dalek_field51_number(FST(SND(SND(edwards_fixed_result_fields scalar)))))):int256`;;
let CLIENT_WRITER_NATIVE_SHARED =
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
    REWRITE_RULE[CLIENT_DH_RFC7748_RECLAMP;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let th=norm(INST[client_writer_edwards_point `dalek_clamped_scalar raw`,`pub:int256`;
    client_writer_edwards_point `word 0:int256`,`retired:int256`] (SPEC_ALL CLIENT_NOISE_WRITER_SHARED_SECRET)) in
  let antecedent,_=dest_imp(concl th) in
  let exec t=let h,_=strip_comb t in is_const h && fst(dest_const h)="ensures" in
  let calls,layout=partition exec (conjuncts antecedent) in
  if length calls<>4 then failwith "expected four native fixed-base invocations" else
  let safety=mk_conj(`aligned 16 (ms:int64)`,dalek_region_layout `[(ms:int64,5488)]` client_noise_writer_fixed_regions) in
  let guard=list_mk_conj(safety::layout) in
  let safety_fact,prior=CONJ_PAIR(ASSUME guard) in
  let supply stack scalar=
    let instance=norm(INST[stack,`base:int64`;scalar,`scalar:int256`;`word(0x514258+208):int64`,`returnaddress:int64`] (SPEC_ALL CLIENT_EDWARDS_PROVIDER_RETURN)) in
    let layout=fst(dest_imp(concl instance)) in
    let bound=prove(mk_imp(safety,layout),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
      FIRST[(ASM_REWRITE_TAC[] THEN NO_TAC);(ALIGNED_WORD_TAC THEN NO_TAC);NONOVERLAPPING_TAC]) in
    MP instance (MP bound safety_fact) in
  let native=flat(map(fun stack->map(supply stack)[`dalek_clamped_scalar raw`;`word 0:int256`])
      [`word_add ms (word 48):int64`;`ms:int64`]) in
  let facts=native @ CONJUNCTS prior in
  let rec build t=if is_conj t then let a,b=dest_conj t in CONJ(build a)(build b)
    else let fact=find(fun h->aconv(concl h)t) facts in EQ_MP(ALPHA(concl fact)t) fact in
  GEN_ALL(DISCH guard(MP th (build antecedent)));;

let CLIENT_WRITER_NATIVE_RETURN = client_writer_record_from_public (SPEC_ALL CLIENT_WRITER_NATIVE_SHARED) (client_writer_edwards_point `dalek_clamped_scalar raw`);;

let CLIENT_WRITER_NATIVE_LAYOUT = client_writer_return_layout (fun _ -> false) 0 CLIENT_WRITER_NATIVE_RETURN;;
