(* The three native outcomes of a 48-byte wire input share one decoder,
   image domain, stack allocation and fixed-base rule. *)
let CANDIDATE_NOISE_READER_COMPLETE_RETURN =
  let accepted=BETA_RULE(SPEC_ALL CANDIDATE_NOISE_READER_RFC7748_AUTHENTICATED_RETURN)
  and rejected=BETA_RULE(SPEC_ALL CANDIDATE_NOISE_READER_RFC7748_REJECT_RETURN) in
  let gy,y=dest_imp(concl accepted) and gn,n=dest_imp(concl rejected) in
  let head,ya=strip_comb y and _,na=strip_comb n in
  let s=`s:armstate` and zero=`x25519_rfc7748_value raw peer=0` in
  let at pred=rand(concl(BETA_CONV(mk_comb(pred,s)))) in
  let common=filter(fun t->not(aconv t zero || aconv t(mk_neg zero))) in
  let conditions=union(common(conjuncts gy))(common(conjuncts gn)) in
  if length(filter is_forall conditions)<>1 then failwith "expected one fixed-base rule" else
  let guard=list_mk_conj conditions in
  let initial=mk_abs(s,list_mk_conj(union(conjuncts(at(el 1 ya)))(conjuncts(at(el 1 na))))) in
  let post=mk_abs(s,mk_cond(zero,at(el 2 na),at(el 2 ya)))
  and frame=mk_cond(zero,el 3 na,el 3 ya) in
  let goal=list_mk_comb(head,[hd ya;initial;post;frame]) in
  let rec collect facts t=
    if is_conj t then let a,b=dest_conj t in CONJ(collect facts a)(collect facts b)
    else let th=find(fun th->aconv(concl th)t)facts in EQ_MP(ALPHA(concl th)t)th in
  let start=at initial in
  let branch th g args condition rule =
    let one=MP th(collect(condition::CONJUNCTS(ASSUME guard))g) in
    let supplied=GEN s(DISCH start (collect (CONJUNCTS(ASSUME start))(at(el 1 args)))) in
    let exact=prove(mk_forall(s,mk_imp(mk_comb(initial,s),mk_comb(el 1 args,s))),
      BETA_TAC THEN ACCEPT_TAC supplied) in
    let run=MATCH_MP ENSURES_PRECONDITION_THM(CONJ exact one) in
    let selected=PURE_REWRITE_CONV[rule;COND_CLAUSES] goal in
    EQ_MP(SYM selected)run in
  let z=ASSUME zero and nz=ASSUME(mk_neg zero) in
  let no=branch rejected gn na z (EQT_INTRO z) and yes=branch accepted gy ya nz (EQF_INTRO nz) in
  GEN_ALL(DISCH guard (DISJ_CASES(SPEC zero EXCLUDED_MIDDLE) no yes));;

let CANDIDATE_NOISE_READER_COMPLETE_LAYOUT =
  noise_reader_complete_layout is_forall 1 CANDIDATE_NOISE_READER_COMPLETE_RETURN;;

(* The all-zero peer is rejected for every private scalar and wire tag. *)
let CANDIDATE_NOISE_READER_ZERO_PEER_RETURN =
  let zero=CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[VAL_WORD_0]
    (SPECL[`raw:int256`;`word 0:int256`] NOISE_DH_ZERO_PEER)) in
  GEN_ALL(REWRITE_RULE[zero] (INST[`word 0:int256`,`peer:int256`]
    (SPEC_ALL CANDIDATE_NOISE_READER_RFC7748_REJECT_RETURN)));;
