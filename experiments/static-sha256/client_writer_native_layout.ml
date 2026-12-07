(* Both installations of the caller's scalar and the two zero-key
   retirements use the same mathematical basepoint, encoded little-endian. *)
let CLIENT_NOISE_WRITER_SHARED_SECRET_RFC7748 =
  GEN_ALL(INST[`word(x25519_rfc7748_value raw (word 9)):int256`,`pub:int256`;
               `word(x25519_rfc7748_value (word 0) (word 9)):int256`,`retired:int256`]
    (SPEC_ALL CLIENT_NOISE_WRITER_SHARED_SECRET));;

(* A single native fixed-base subroutine contract serves all four physical
   calls. Its input and output are the two 32-byte temporaries immediately
   above the supplied 4,864-byte scratch region. *)
let client_noise_writer_fixed_base_rule =
  let site=`word(0x514258+208):int64` in
  let call=subst[`returnaddress:int64`,site] (vsubst
    [`client_noise_writer_fixed_images`,`D:armstate->bool`;`base:int64`,`ms:int64`;
     `word(x25519_rfc7748_value scalar (word 9)):int256`,`point:int256`] client_noise_public_fixed_base_call) in
  let layout=mk_conj(`aligned 16 (base:int64)`,
    dalek_region_layout `[(base:int64,4992)]` client_noise_writer_fixed_regions) in
  list_mk_forall([`base:int64`;`scalar:int256`;`returnaddress:int64`],mk_imp(layout,call));;
let CLIENT_NOISE_WRITER_SHARED_FROM_FIXED_BASE_RULE =
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
    REWRITE_RULE[CLIENT_DH_RFC7748_RECLAMP;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let th=norm(SPEC_ALL CLIENT_NOISE_WRITER_SHARED_SECRET_RFC7748) in
  let antecedent,_=dest_imp(concl th) in
  let exec t=let h,_=strip_comb t in is_const h && fst(dest_const h)="ensures" in
  let calls,layout=partition exec (conjuncts antecedent) in
  if length calls<>4 then failwith "expected four native fixed-base invocations" else
  let safety=mk_conj(`aligned 16 (ms:int64)`,dalek_region_layout `[(ms:int64,5488)]` client_noise_writer_fixed_regions) in
  let guard=list_mk_conj(client_noise_writer_fixed_base_rule::safety::layout) in
  let rule,remaining=CONJ_PAIR(ASSUME guard) in let safety_fact,prior=CONJ_PAIR remaining in
  let supply stack scalar=
    let instance=norm(SPECL[stack;scalar;`word(0x514258+208):int64`] rule) in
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

let client_noise_writer_shared_layout execution count theorem =
  let predicate,_=dest_imp(concl(SPEC_ALL theorem)) in
  let at n=mk_comb(`word:num->int64`,mk_small_numeral(0x60001000+n)) in
  let pointers=[-5120,`ms:int64`;912,`adapter:int64`;1040,`state:int64`;1232,`peer:int64`;
                1296,`dst:int64`;1424,`obj:int64`;1552,`shaobj:int64`;1936,`private:int64`] in
  let calls,layout=partition execution (conjuncts predicate) in
  if length calls<>count || not(forall(fun t->subset(frees t)(map snd pointers)) layout) then failwith "unexpected writer layout or call premises" else
  let goal=vsubst(map(fun (n,v)->at n,v)pointers)(list_mk_conj layout) in
  prove(goal,REWRITE_TAC[client_initial_sha_layout;client_dalek_native_ladder_layout;dalek_loop_geometry;
    client_noise_snow_tail_layout;ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let CLIENT_NOISE_WRITER_SHARED_LAYOUT =
  let native t=let h,_=strip_comb t in is_const h && fst(dest_const h)="ensures" in
  client_noise_writer_shared_layout native 4 CLIENT_NOISE_WRITER_SHARED_SECRET_RFC7748;;
