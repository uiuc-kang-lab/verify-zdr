(* Apply the checked native step at the seven concrete loop counters. The last
   branch falls through to the output copy with all eight rows exposed. *)
let CANDIDATE_EDWARDS_TABLE_SEVEN =
 let input=`(x,y,z,w):(num->num)#(num->num)#(num->num)#(num->num)` in
 let guard=mk_conj(`edwards_table_geometry pc sp deep point out`,mk_comb(`edwards_table_extended_ok`,input)) in
 let ctx=ASSUME guard in
 let frame=vsubst[`deep:int64`,`low:int64`]edwards_table_work_frame in
 let one i=let n=mk_small_numeral i in let scoped=INST[n,`k:num`](SPEC_ALL CANDIDATE_EDWARDS_TABLE_STEP) in
   let raw=MP scoped(CONJ(CONJ(CONJUNCT1 ctx)(EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<"(n,`7`)))))(CONJUNCT2 ctx)) in
   let h,a=strip_comb(concl raw) in let inc=MP(INST[n,`k:num`](SPEC_ALL EDWARDS_TABLE_STEP_SUBSUMED))(EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<"(n,`7`)))) in
   let enlarged=MP(prove(mk_imp(guard,list_mk_comb(h,[hd a;el 1 a;el 2 a;frame])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
     EXISTS_TAC(el 3 a) THEN CONJ_TAC THENL[ACCEPT_TAC inc;ACCEPT_TAC raw]))ctx in
   CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[ARITH]enlarged) in
 let rec run i=if i=0 then one 0 else MATCH_MP ENSURES_TRANS(CONJ(run(i-1))(one i)) in
 let joined=run 6 in let h,a=strip_comb(concl joined) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd a;el 1 a;el 2 a;frame])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
   EXISTS_TAC(el 3 a) THEN CONJ_TAC THENL[REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC joined]));;
