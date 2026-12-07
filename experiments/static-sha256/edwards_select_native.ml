let EDWARDS_SELECT_CHOSEN_BOUND = prove
 (`!rows mag. mag<9 /\ (!k i. k<8 /\ i<5 ==> val((rows:num->num->int64) k (15+i))<2 EXP 52)
    ==> !i. i<5 ==> val(edwards_select_chosen rows mag (15+i))<2 EXP 52`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[edwards_select_chosen] THEN
  ASM_CASES_TAC `mag=0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[edwards_select_neutral] THEN COND_CASES_TAC THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV));
    FIRST_ASSUM(fun h->MATCH_MP_TAC(SPECL[`mag-1`;`i:num`]h)) THEN ASM_ARITH_TAC]);;
let CANDIDATE_EDWARDS_SELECT_NATIVE =
 let guard=`edwards_select_layout pc sp bb table /\ mag<9 /\ (neg ==> 0<mag) /\
   nonoverlapping (sp,224) (out,160) /\ nonoverlapping (out,160) (word pc,628) /\
   (!k i. k<8 /\ i<5 ==> val((rows:num->num->int64) k (15+i)) < 2 EXP 52)` in
 let a=`edwards_select_chosen rows mag` in let at th=INST[a,`a:num->int64`](SPEC_ALL th) in
 let guarded th=MP th (MP(prove(mk_imp(guard,fst(dest_imp(concl th))),
  STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC(SPEC_ALL EDWARDS_SELECT_CHOSEN_BOUND) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(fun h->if fst(strip_comb(concl h))=`edwards_select_layout` then MAP_FIRST MATCH_ACCEPT_TAC (CONJUNCTS(REWRITE_RULE[edwards_select_layout]h)) else failwith "selector layout")])) (ASSUME guard)) in
 let refit p th =let h,r=strip_comb(concl th) in let newterm=list_mk_comb(h,[hd r;p;el 2 r;el 3 r]) in
   MP(prove(mk_imp(guard,newterm),DISCH_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 r) THEN CONJ_TAC THENL
    [REWRITE_TAC[edwards_select_data;edwards_select_choice_code;edwards_select_saved;edwards_select_accumulator] THEN
     BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
     ACCEPT_TAC th]))(ASSUME guard) in
 let append t u=let _,r=strip_comb(concl t) in MATCH_MP ENSURES_TRANS(CONJ t(refit(el 2 r)u)) in
 let entry=guarded(SPEC_ALL CANDIDATE_EDWARDS_SELECT_ENTRY_SCAN) and sign=guarded(at CANDIDATE_EDWARDS_SELECT_SIGN_CHOICE)
 and finish=guarded(at CANDIDATE_EDWARDS_SELECT_SIGNED_RETURN) in
 GEN_ALL(DISCH guard(append(append entry sign)finish));;
