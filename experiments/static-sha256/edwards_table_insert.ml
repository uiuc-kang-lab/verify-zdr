let CANDIDATE_EDWARDS_TABLE_INSERT =
 let conv=INST[`word(160*k):int64`,`off:int64`](SPEC_ALL CANDIDATE_EDWARDS_TABLE_CONVERT) in
 let adv=INST[`edwards_niels_row(edwards_niels_limbs(x,y,z,t))`,`row:num->int64`](SPEC_ALL CANDIDATE_EDWARDS_TABLE_ADVANCE) in
 let guard=mk_conj(fst(dest_imp(concl conv)),
   `k<7 /\ nonoverlapping(word_add slot (word 160):int64,160)(word pc,1260) /\
    nonoverlapping(word_add slot (word 160),160)(word_add sp (word 1304),160)`) in
 let ctx=ASSUME guard in let first=MP conv(CONJUNCT1 ctx) and second=MP adv(MP(prove(mk_imp(guard,fst(dest_imp(concl adv))),
   REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]))ctx) in
 let _,r=strip_comb(concl first) and h,a=strip_comb(concl second) in
 let adapted=MP(prove(mk_imp(guard,list_mk_comb(h,[hd a;el 2 r;el 2 a;el 3 a])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 a) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[edwards_table_mul_data;edwards_niels_limbs;edwards_niels_row;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC second]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ first adapted)));;
