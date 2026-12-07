let CANDIDATE_EDWARDS_SELECT_ABI = edwards_group_abi CANDIDATE_EDWARDS_SELECT_NATIVE
 `MAYCHANGE[X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE[memory :> bytes(sp,224);memory :> bytes(bb,16);memory :> bytes(out,160)]`;;
let CANDIDATE_EDWARDS_SELECT_VALUE =
 let abi=SPEC_ALL CANDIDATE_EDWARDS_SELECT_ABI in let guard,g=dest_imp(concl abi) in let h,args=strip_comb g in
 let a=`edwards_select_chosen rows mag` in let signed=SPECL[a;`neg:bool`] EDWARDS_SELECT_SIGNED_RESIDUES in
 let assumptions=CONJUNCTS(ASSUME guard) in
 let bounds=MP(SPECL[`rows:num->num->int64`;`mag:num`] EDWARDS_SELECT_CHOSEN_BOUND)
   (CONJ(el 1 assumptions)(last assumptions)) in
 let valth=MP signed bounds in let s,post=dest_abs(el 2 args) in
 let claim=list_mk_comb(h,[hd args;el 1 args;mk_abs(s,mk_conj(post,concl valth));el 3 args]) in
 GEN_ALL(prove(mk_imp(guard,claim),DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC(el 2 args) THEN CONJ_TAC THENL
   [BETA_TAC THEN REPEAT STRIP_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ACCEPT_TAC valth];
    ACCEPT_TAC(MP abi(ASSUME guard))]));;
