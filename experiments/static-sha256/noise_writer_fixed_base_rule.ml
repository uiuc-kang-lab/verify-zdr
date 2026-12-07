(* A single native fixed-base subroutine contract serves all four physical
   calls. Its input and output are the two 32-byte temporaries immediately
   above the supplied 4,864-byte scratch region. *)
let noise_writer_fixed_base_rule =
  let site=`word(0xb41bd0+208):int64` in
  let call=subst[`returnaddress:int64`,site] (vsubst
    [`noise_writer_fixed_images`,`D:armstate->bool`;`base:int64`,`ms:int64`;
     `word(x25519_rfc7748_value scalar (word 9)):int256`,`point:int256`] noise_public_fixed_base_call) in
  let layout=mk_conj(`aligned 16 (base:int64)`,
    dalek_region_layout `[(base:int64,4992)]` noise_writer_fixed_regions) in
  list_mk_forall([`base:int64`;`scalar:int256`;`returnaddress:int64`],mk_imp(layout,call));;
let CANDIDATE_NOISE_WRITER_SHARED_FROM_FIXED_BASE_RULE =
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
    REWRITE_RULE[NOISE_DH_RFC7748_RECLAMP;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let th=norm(SPEC_ALL CANDIDATE_NOISE_WRITER_SHARED_SECRET_RFC7748) in
  let antecedent,_=dest_imp(concl th) in
  let exec t=let h,_=strip_comb t in is_const h && fst(dest_const h)="ensures" in
  let calls,layout=partition exec (conjuncts antecedent) in
  if length calls<>4 then failwith "expected four native fixed-base invocations" else
  let safety=mk_conj(`aligned 16 (ms:int64)`,dalek_region_layout `[(ms:int64,5520)]` noise_writer_fixed_regions) in
  let guard=list_mk_conj(noise_writer_fixed_base_rule::safety::layout) in
  let rule,remaining=CONJ_PAIR(ASSUME guard) in let safety_fact,prior=CONJ_PAIR remaining in
  let supply stack scalar=
    let instance=norm(SPECL[stack;scalar;`word(0xb41bd0+208):int64`] rule) in
    let layout=fst(dest_imp(concl instance)) in
    let bound=prove(mk_imp(safety,layout),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
      FIRST[(ASM_REWRITE_TAC[] THEN NO_TAC);(ALIGNED_WORD_TAC THEN NO_TAC);NONOVERLAPPING_TAC]) in
    MP instance (MP bound safety_fact) in
  let native=flat(map(fun stack->map(supply stack)[`dalek_clamped_scalar raw`;`word 0:int256`])
      [`word_add ms (word 16):int64`;`ms:int64`]) in
  let facts=native @ CONJUNCTS prior in
  let rec build t=if is_conj t then let a,b=dest_conj t in CONJ(build a)(build b)
    else let fact=find(fun h->aconv(concl h)t) facts in EQ_MP(ALPHA(concl fact)t) fact in
  GEN_ALL(DISCH guard(MP th (build antecedent)));;
