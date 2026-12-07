let edwards_table_values native =
 let th=SPEC_ALL native in let guard,g=dest_imp(concl th) in let h,a=strip_comb g in
 let s,old=dest_abs(el 2 a) and p=`(x,y,z,w):(num->num)#(num->num)#(num->num)#(num->num)` in
 let ctx=ASSUME guard and vals=
  vsubst[p,`p:(num->num)#(num->num)#(num->num)#(num->num)`]
   `!k. k<8 ==> edwards_table_lookup_ok(edwards_table_rows p k) /\
      edwards_coordinates(edwards_table_rows p k)=edwards_niels_coords edwards_table_d (edwards_table_multiple (edwards_coordinates p) k)` in
 let post=mk_abs(s,mk_conj(old,vals)) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd a;el 1 a;post;el 3 a])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 a) THEN CONJ_TAC THENL
   [BETA_TAC THEN GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    CONJ_TAC THENL[MATCH_ACCEPT_TAC(SPEC `k:num`(MP(SPEC p EDWARDS_TABLE_ROWS_OK)(CONJUNCT2 ctx)));
                   MATCH_ACCEPT_TAC(SPEC `k:num`(MP(SPEC p EDWARDS_TABLE_MULTIPLES)(CONJUNCT2 ctx)))];
    ACCEPT_TAC(MP th ctx)]));;
let CANDIDATE_EDWARDS_TABLE_VALUE = edwards_table_values CANDIDATE_EDWARDS_TABLE_NATIVE;;
let CANDIDATE_EDWARDS_TABLE_ABI = edwards_table_values (edwards_group_abi CANDIDATE_EDWARDS_TABLE_NATIVE
 `MAYCHANGE[X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE[memory :> bytes(sp,1888);memory :> bytes(deep,576);memory :> bytes(out,1280)]`);;
