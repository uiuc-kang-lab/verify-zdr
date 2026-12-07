(* Complete the four native output field products and restore every saved GPR
   when the counted loop has exhausted the last digit. *)
let edwards_scalar_output_layout = new_definition
 `edwards_scalar_output_layout sp deep out <=>
    edwards_scalar_loop_layout sp deep /\ nonoverlapping(out,160)(deep,576) /\ nonoverlapping(out,160)(sp,2016) /\
    ALL (nonoverlapping(out,160)) [(word 0xb47268:int64,1556);(word 0xb45f20,664)]`;;
let CANDIDATE_EDWARDS_SCALAR_LOOP_RETURN =
 let q=`edwards_scalar_rounds point digits 63` and v=`q:(num->num)#(num->num)#(num->num)#(num->num)` in
 let parts=map(fun t->vsubst[q,v]t)[`FST(q:(num->num)#(num->num)#(num->num)#(num->num))`;
    `FST(SND(q:(num->num)#(num->num)#(num->num)#(num->num)))`;
    `FST(SND(SND(q:(num->num)#(num->num)#(num->num)#(num->num))))`;
    `SND(SND(SND(q:(num->num)#(num->num)#(num->num)#(num->num))))`] in
 let native=REWRITE_RULE[PAIR](INST([`0xb47268`,`pc:num`;`word_add deep (word 352):int64`,`low:int64`] @
       zip parts [`a:num->num`;`b:num->num`;`c:num->num`;`d:num->num`])(SPEC_ALL CANDIDATE_EDWARDS_SCALAR_OUTPUT_RETURN)) in
 let guard=mk_conj(`edwards_scalar_output_layout sp deep out`,mk_comb(`edwards_completed_in_range`,q)) in
 let ctx=ASSUME guard in
 let allowed=MP(prove(mk_imp(guard,fst(dest_imp(concl native))),REWRITE_TAC[edwards_scalar_output_layout;edwards_scalar_loop_layout;ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC(REWRITE_RULE[ARITH](SPEC q EDWARDS_TABLE_COMPLETED_BOUNDS)) THEN ASM_REWRITE_TAC[] THEN NO_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC]))ctx in
 let run=MP native allowed in let h,r=strip_comb(concl run) and s=`s:armstate` in
 let pre=mk_abs(s,mk_conj(`edwards_scalar_loop_state sp point digits 63 s`,mk_comb(edwards_scalar_saved_state,s))) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd r;pre;el 2 r;el 3 r])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC(el 1 r) THEN BETA_TAC THEN CONJ_TAC THENL
      [REWRITE_TAC[edwards_scalar_loop_state;edwards_scalar_loop_data;ARITH] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
       ACCEPT_TAC run]));;
