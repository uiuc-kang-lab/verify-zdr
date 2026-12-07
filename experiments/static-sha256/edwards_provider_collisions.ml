(* Change the postcondition while retaining the actual instruction relation,
   entry predicate and write frame. *)
let edwards_public_map_post state run project =
  let head,[step;pre;post;frame] = strip_comb(concl run) in
  let prior = rhs(concl(BETA_CONV(mk_comb(post,state)))) in
  let result = project(ASSUME prior) in
  let lift = GEN state(DISCH prior result) in
  let target = list_mk_comb(head,[step;pre;mk_abs(state,concl result);frame]) in
  let rule = prove(mk_imp(mk_conj(concl lift,concl run),target),
    STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC post THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN ASM_REWRITE_TAC[]) in
  MP rule(CONJ lift run);;

let edwards_public_add_post state run extend =
  edwards_public_map_post state run (fun old -> CONJ old (extend old));;

let CANDIDATE_EDWARDS_PROVIDER_PUBLIC_BYTES =
  let th = SPEC_ALL CANDIDATE_NOISE_WRITER_FIXED_BASE_RULE in
  let guard = fst(dest_imp(concl th)) in
  let bytes old = MATCH_MP EDWARDS_FIXED_WORD_BYTES (last(CONJUNCTS old)) in
  GEN_ALL(DISCH guard(edwards_public_add_post `s:armstate` (MP th(ASSUME guard)) bytes));;

let CANDIDATE_EDWARDS_PROVIDER_COLLISION_CLASS =
  let th = SPEC_ALL CANDIDATE_EDWARDS_PROVIDER_PUBLIC_BYTES in
  let guard = fst(dest_imp(concl th)) in
  let comparison = REWRITE_RULE[LET_DEF;LET_END_DEF]
    (SPECL[`scalar:int256`;`other:int256`] DALEK_FIXED_BASE_ENCODED_REMAINDERS) in
  let classify output = GEN `other:int256` (SUBS[SYM(last(CONJUNCTS output))] comparison) in
  GEN_ALL(DISCH guard(edwards_public_add_post `s:armstate` (MP th(ASSUME guard)) classify));;

(* The two calls have separate scalars, entry states, stacks and returns. *)
let CANDIDATE_EDWARDS_PROVIDER_TWO_PUBLIC_OUTPUTS =
  let first = INST [`base1:int64`,`base:int64`; `scalar1:int256`,`scalar:int256`;
                    `lr1:int64`,`returnaddress:int64`]
    (SPEC_ALL CANDIDATE_EDWARDS_PROVIDER_COLLISION_CLASS) in
  let second = INST [`base2:int64`,`base:int64`; `scalar2:int256`,`scalar:int256`;
                     `lr2:int64`,`returnaddress:int64`]
    (SPEC_ALL CANDIDATE_EDWARDS_PROVIDER_PUBLIC_BYTES) in
  let guard = mk_conj(fst(dest_imp(concl first)),fst(dest_imp(concl second))) in
  let one,two = CONJ_PAIR(ASSUME guard) in
  let second_return left =
    let test = SPEC `scalar2:int256` (last(CONJUNCTS left)) in
    edwards_public_add_post `s2:armstate` (MP second two)
      (fun right -> SUBS[SYM(last(CONJUNCTS right))] test) in
  GEN_ALL(DISCH guard(edwards_public_add_post `s1:armstate` (MP first one) second_return));;

(* Separate states allow the fixed-base calls to use the same concrete stack
   address. The instruction and public data images coexist with every seed. *)
let CANDIDATE_EDWARDS_TWO_PUBLIC_EXECUTIONS =
  let base = `word 0x10000000:int64` in
  let pair = INST [base,`base1:int64`; base,`base2:int64`]
    (SPEC_ALL CANDIDATE_EDWARDS_PROVIDER_TWO_PUBLIC_OUTPUTS) in
  let geometry = prove(fst(dest_imp(concl pair)),
    REWRITE_TAC[ALL; ALLPAIRS; NONOVERLAPPING_QFREE; DIMINDEX_64; aligned] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV) in
  let entry scalar lr =
    let th = INST [base,`base:int64`; scalar,`scalar:int256`; lr,`returnaddress:int64`]
      (SPEC_ALL CANDIDATE_EDWARDS_PROVIDER_ENTRY_EXISTS) in
    MP th (CONJUNCT1 geometry) in
  let run_from_entry exists_state guarantee =
    let steps = BETA_RULE(ONCE_REWRITE_RULE[ensures] guarantee) in
    let s,body = dest_forall(concl steps) in
    let pre,outcome = dest_imp body in
    let v,initial = dest_exists(concl exists_state) in
    let selected = mk_select(v,initial) in
    let witness = SELECT_RULE exists_state in
    let reached = MP(SPEC selected steps) witness in
    EXISTS(mk_exists(s,mk_conj(pre,outcome)),selected)(CONJ witness reached) in
  let first = entry `scalar1:int256` `lr1:int64`
  and second = entry `scalar2:int256` `lr2:int64` in
  let both = edwards_public_map_post `s1:armstate` (MP pair geometry)
    (fun outer -> CONJ (CONJUNCT1 outer) (run_from_entry second (CONJUNCT2 outer))) in
  GEN_ALL(run_from_entry first both);;
