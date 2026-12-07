(* The native subtract, compare and conditional branch select the next
   lower window, or the final conversion, without touching the accumulated point. *)
let EDWARDS_SCALAR_COMPLETED_MEMORY = prove
 (`!ptr q s t. read memory t=read memory s /\ edwards_completed_at ptr q s ==> edwards_completed_at ptr q t`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_completed_at;DALEK_FIELD51_AT_COMPONENTS;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;
let CANDIDATE_EDWARDS_SCALAR_COUNTED_EXIT =
 let step=REWRITE_RULE[SOME_FLAGS](INST[`0xb47268`,`pc:num`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_DIGIT_BRANCH)) in
 let g,en=dest_imp(concl step) in let h,v=strip_comb en in let f=el 3 v and wide=edwards_scalar_loop_frame in
 let guard=mk_conj(`edwards_scalar_loop_layout sp deep`,g) in let ctx=ASSUME guard in
 let sub=prove(vsubst[f,`a:armstate->armstate->bool`;wide,`b:armstate->armstate->bool`]
  `(a:armstate->armstate->bool) subsumed b`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
 let table=MP(SPEC_ALL EDWARDS_SCALAR_LOOP_DATA_STABLE)(CONJUNCT1 ctx) in
 let d=`\s. edwards_scalar_loop_data sp point digits s /\ edwards_completed_at (word_add sp (word 1632)) q s` in
 let keep=MP(prove(mk_imp(guard,vsubst[f,`fr:armstate->armstate->bool`;d,`D:armstate->bool`]
  `!s t:armstate. D s /\ fr s t ==> D t`),DISCH_TAC THEN MAP_EVERY X_GEN_TAC[`s:armstate`;`t:armstate`] THEN BETA_TAC THEN DISCH_THEN(fun both->
  let data,r=CONJ_PAIR both in let old,acc=CONJ_PAIR data in
  let world=MATCH_MP table(CONJ old(MATCH_MP(REWRITE_RULE[subsumed] sub)r)) in
  let memory=MP(edwards_no_memory f)r in let point=MATCH_MP EDWARDS_SCALAR_COMPLETED_MEMORY(CONJ memory acc) in
  ACCEPT_TAC(CONJ world point))))ctx in
 let run=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ keep(MP step(CONJUNCT2 ctx)))) in
 let _,z=strip_comb(concl run) in let from=`edwards_scalar_body_state sp point digits k 1456 1632 q` in
 let adapted=MP(prove(mk_imp(guard,list_mk_comb(h,[hd z;from;el 2 z;f])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 z) THEN CONJ_TAC THENL[
   BETA_TAC THEN REWRITE_TAC[edwards_scalar_body_state;edwards_scalar_loop_data;edwards_scalar_product_code] THEN
     GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
   ACCEPT_TAC run]))ctx in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd z;from;el 2 z;wide])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC f THEN CONJ_TAC THENL[ACCEPT_TAC sub;ACCEPT_TAC adapted]));;
