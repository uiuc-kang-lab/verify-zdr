(* A twenty-word row represents four consecutive field coordinates. *)
let edwards_niels_row = new_definition
 `edwards_niels_row (a,b,c,d) j:int64 =
    if j<5 then word(a j) else if j<10 then word(b(j-5)) else
    if j<15 then word(c(j-10)) else word(d(j-15))`;;
let CANDIDATE_EDWARDS_TABLE_INITIAL =
 let fst_run=SPEC_ALL CANDIDATE_EDWARDS_TABLE_FIRST_NIELS in let guard,body=dest_imp(concl fst_run) in
 let _,args=strip_comb body in let mid=el 2 args in
 let snd_run=INST[`edwards_niels_row(edwards_niels_limbs(x,y,z,t))`,`row:num->int64`](SPEC_ALL CANDIDATE_EDWARDS_TABLE_FILL) in
 let ctx=ASSUME guard in let raw=MP snd_run (MP(prove(mk_imp(guard,fst(dest_imp(concl snd_run))),
    REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]))ctx) in
 let h,r=strip_comb(concl raw) in let post=el 2 r in let widened=MP(prove(mk_imp(guard,list_mk_comb(h,[hd r;mid;post;el 3 r])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 r) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[edwards_niels_limbs;edwards_niels_row;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC raw]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ(MP fst_run ctx)widened)));;
