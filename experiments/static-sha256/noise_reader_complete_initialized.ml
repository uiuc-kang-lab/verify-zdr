(* The bank and wire constructed for the original gate also satisfy the
   entry condition of the composed three-outcome proof. *)
let CANDIDATE_NOISE_READER_COMPLETE_ENTRY =
  let native=INST noise_reader_complete_allocation (SPEC_ALL CANDIDATE_NOISE_READER_COMPLETE_RETURN) in
  let _,e=dest_imp(concl native) in let state,pre=dest_abs(el 1(snd(strip_comb e))) in
  let initialized=SPEC_ALL CANDIDATE_NOISE_READER_INITIAL_WIRE in
  let s,available=dest_exists(concl initialized) in let facts=CONJUNCTS(ASSUME available) in
  let rec have t=if is_conj t then let a,b=dest_conj t in CONJ(have a)(have b)
    else let th=find(fun th->aconv(concl th)t)facts in EQ_MP(ALPHA(concl th)t)th in
  let final=EXISTS(mk_exists(state,pre),s)(have(vsubst[s,state]pre)) in
  GEN_ALL(CHOOSE(s,initialized)final);;

(* Apply the 48-byte reader guarantee to this inhabited memory
   configuration, retaining only the native fixed-base execution premise. *)
let CANDIDATE_NOISE_READER_COMPLETE_EXECUTION =
  let native=INST noise_reader_complete_allocation (SPEC_ALL CANDIDATE_NOISE_READER_COMPLETE_RETURN) in
  let guard,_=dest_imp(concl native) in
  let leaf=find is_forall(conjuncts guard) in
  let facts=ASSUME leaf::CONJUNCTS CANDIDATE_NOISE_READER_COMPLETE_LAYOUT in
  let rec assemble t=
    if is_conj t then let a,b=dest_conj t in CONJ(assemble a)(assemble b)
    else let th=find(fun th->aconv(concl th)t)facts in EQ_MP(ALPHA(concl th)t)th in
  let steps=REWRITE_RULE[ensures](MP native(assemble guard)) in
  let s,rule=dest_forall(concl steps) in let pre,post=dest_imp rule in
  let initial=SPEC_ALL CANDIDATE_NOISE_READER_COMPLETE_ENTRY in
  let v,initial_pre=dest_exists(concl initial) in
  let pick=mk_select(v,initial_pre) in
  let pre_witness=SELECT_RULE initial in
  let outcome=MP(SPEC pick steps)pre_witness in
  let both=EXISTS(mk_exists(s,mk_conj(pre,post)),pick)(CONJ pre_witness outcome) in
  GEN_ALL(DISCH leaf both);;
