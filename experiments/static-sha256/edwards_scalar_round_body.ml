(* Four nontrivial native doubles, extended conversion, signed table lookup
   and the native point add all execute before the machine counter update. *)
let CANDIDATE_EDWARDS_SCALAR_ROUND_BODY =
 let q=`q:(num->num)#(num->num)#(num->num)#(num->num)` and dbl=`edwards_scalar_double_limbs 4 q` in
 let values=[SPEC_ALL CANDIDATE_EDWARDS_SCALAR_ROUND_DOUBLES;
   INST[dbl,q](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_ROUND_PRODUCTS);
   INST[mk_icomb(`edwards_table_extended_limbs`,dbl),q](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_ROUND_ADD)] in
 let guard=`edwards_scalar_loop_layout sp deep /\ k<63 /\ edwards_table_extended_ok point /\ edwards_completed_in_range q /\
   --(&8)<=ival((digits:num->byte) k) /\ ival(digits k)<= &8` in let ctx=ASSUME guard in
 let runs=map(fun th->MP th(MP(prove(mk_imp(guard,fst(dest_imp(concl th))),STRIP_TAC THEN
    ASM_SIMP_TAC[EDWARDS_SCALAR_WINDOW_DOUBLINGS;EDWARDS_TABLE_EXTEND_OK]))ctx))values in
 let id=prove(vsubst[edwards_scalar_group_frame,`fr:armstate->armstate->bool`] `(fr:armstate->armstate->bool) ,, fr = fr`,
   REWRITE_TAC dalek_power_abi THEN MAYCHANGE_IDEMPOT_TAC) in
 let total=end_itlist(fun first second->MATCH_MP ENSURES_TRANS_SIMPLE(CONJ id(CONJ first second)))runs in
 GEN_ALL(DISCH guard(REWRITE_RULE[GSYM edwards_scalar_round]total));;
