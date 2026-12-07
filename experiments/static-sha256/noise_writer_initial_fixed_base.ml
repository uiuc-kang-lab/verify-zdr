(* Replace both Snow method executions in the writer entry proof by their
   actual native fixed-base calls. They run on the installed and retired
   scalars respectively, each with the same real 4,992-byte setter stack. *)
let CANDIDATE_NOISE_WRITER_ENTRY_TO_DH_FROM_FIXED_BASE =
  let writer=SPEC_ALL CANDIDATE_NOISE_WRITER_ENTRY_TO_DH_FROM_SET in
  let premise,_=dest_imp(concl writer) in
  let terms=conjuncts premise in
  let is_execution t=let h,_=strip_comb t in is_const h && fst(dest_const h)="ensures" in
  let calls,other=partition is_execution terms in
  if length calls<>2 then failwith "expected both native Snow setters" else
  let refine=map (fun t->PART_MATCH (snd o dest_imp) CANDIDATE_SNOW_SET_FROM_FIXED_BASE t) calls in
  let fixed=itlist (union o conjuncts o fst o dest_imp o concl) refine other in
  let guard=list_mk_conj fixed in
  let facts=CONJUNCTS(ASSUME guard) in
  let rec from facts t=
    if is_conj t then let a,b=dest_conj t in CONJ(from facts a)(from facts b)
    else let th=find (fun th->aconv(concl th)t) facts in EQ_MP(ALPHA(concl th)t) th in
  let setters=map(fun th->MP th (from facts (fst(dest_imp(concl th))))) refine in
  GEN_ALL(DISCH guard (MP writer (from (setters @ facts) premise)));;
