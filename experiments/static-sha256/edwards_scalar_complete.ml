(* The actual arbitrary-base Dalek scalar multiply, from its external ABI
   through all windows, four final field products and its real return. *)
let CANDIDATE_EDWARDS_SCALAR_COMPLETE =
 let base=`(x,y,z,w):(num->num)#(num->num)#(num->num)#(num->num)` and pt=`point:(num->num)#(num->num)#(num->num)#(num->num)` in
 let digits=`edwards_scalar_digit_array raw` in
 let prefix=INST[`tabledeep:int64`,`deep:int64`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_LOOP_READY)
 and body=INST[base,pt](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_ALL_ROUNDS) and
 ret=INST[base,pt;digits,`digits:num->byte`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_LOOP_RETURN) in
 let first,_=dest_imp(concl prefix) and second,_=dest_imp(concl body) in
 let g=list_mk_conj[first;second;`edwards_scalar_output_layout sp deep out`] in let ctx=ASSUME g in
 let ranges=MP(SPECL[base;digits]EDWARDS_SCALAR_ROUNDS_RANGE)(CONJ(CONJUNCT1(CONJUNCT2(CONJUNCT1(CONJUNCT2 ctx))))
      (MATCH_MP EDWARDS_SCALAR_DIGIT_ARRAY_RANGE(CONJUNCT2(CONJUNCT2(CONJUNCT1(CONJUNCT2 ctx)))))) in
 let one=MP prefix(CONJUNCT1 ctx) and two=MP body(CONJUNCT1(CONJUNCT2 ctx)) and
 three=BETA_RULE(MP ret(CONJ(CONJUNCT2(CONJUNCT2 ctx))(MP(SPEC `63`ranges)(ARITH_RULE `63<=63`)))) in
 let h,r=strip_comb(concl one) and _,b=strip_comb(concl two) in
 let initial=MP(prove(mk_imp(g,list_mk_comb(h,[hd r;el 1 r;el 1 b;el 3 r])),DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 r) THEN BETA_TAC THEN CONJ_TAC THENL
    [REWRITE_TAC[edwards_scalar_table_live] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC one]))ctx in
 let full=MATCH_MP ENSURES_TRANS(CONJ(MATCH_MP ENSURES_TRANS(CONJ initial two))three) in
 GEN_ALL(DISCH g full);;
