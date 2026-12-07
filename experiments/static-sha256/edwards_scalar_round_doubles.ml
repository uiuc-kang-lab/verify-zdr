(* Carry the fixed table, all signed digits and the integer counter through
   the four linked doubles at their actual return PCs. *)
let CANDIDATE_EDWARDS_SCALAR_ROUND_DOUBLES =
 let four=INST[`word_add deep (word 160):int64`,`deep:int64`;`q:(num->num)#(num->num)#(num->num)#(num->num)`,`p:(num->num)#(num->num)#(num->num)#(num->num)`]
     (SPEC_ALL CANDIDATE_EDWARDS_SCALAR_FOUR_DOUBLES) in
 let guard=`edwards_scalar_loop_layout sp deep /\ edwards_completed_in_range q` in let ctx=ASSUME guard in
 let valid=MP(prove(mk_imp(guard,fst(dest_imp(concl four))),REWRITE_TAC[edwards_scalar_double_layout] THEN EDWARDS_SCALAR_BODY_GEOMETRY_TAC))ctx in
 let lift=edwards_scalar_body_carry guard ctx `point:(num->num)#(num->num)#(num->num)#(num->num)` (MP four valid) in
 let h,w=strip_comb(concl lift) in let s=`edwards_scalar_body_state sp point digits k 852 1632 q`
 and t=`edwards_scalar_body_state sp point digits k 1300 1632 (edwards_scalar_double_limbs 4 q)` in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd w;s;t;el 3 w])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[el 1 w;el 2 w] THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[edwards_scalar_body_state;edwards_scalar_double_state;edwards_scalar_loop_data;edwards_scalar_double_images;ARITH] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[edwards_scalar_body_state;edwards_scalar_double_state;ARITH] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC lift]));;
