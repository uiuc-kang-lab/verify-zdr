(* Relate the ten vector loads and stores of the lower-window selector
   handoff to the extended point produced by the fourth native doubling. *)
let edwards_scalar_full_pair = new_definition
 `edwards_scalar_full_pair q i:int128=word_join(edwards_niels_row q (2*i+1))(edwards_niels_row q (2*i))`;;
let EDWARDS_SCALAR_FULL_ROW = prove
 (`!ptr q s. edwards_completed_at ptr q s ==> edwards_native_table_row ptr q s`,
  REWRITE_TAC[FORALL_PAIR_THM;edwards_native_table_row;edwards_completed_at;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[edwards_niels_row;el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS;WORD_ADD_0;ARITH] THEN
  ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;WORD_ADD_0;ARITH]);;
let CANDIDATE_EDWARDS_SCALAR_LOWER_SELECT_FIELDS =
 let q=`(ex,ey,ez,et):(num->num)#(num->num)#(num->num)#(num->num)` and s=`s:armstate` in
 let th=INST[mk_comb(`edwards_scalar_full_pair`,q),`pairs:num->int128`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_LOWER_SELECT_CALL) in
 let g,c=dest_imp(concl th) in let h,a=strip_comb c in
 let at off=list_mk_comb(`edwards_completed_at`,[edwards_select_offset `sp:int64` off;q;s]) in
 let replace p off=mk_abs(s,list_mk_conj(butlast(conjuncts(snd(dest_abs p)))@[at off])) in
 let row=prove(`!sp off q s. edwards_scalar_extended_words sp off (edwards_scalar_full_pair q) s <=>
    edwards_native_table_row (word_add sp (word off)) q s`,
   REWRITE_TAC[edwards_scalar_extended_words;edwards_native_table_row;edwards_scalar_full_pair;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) in
 GEN_ALL(prove(mk_imp(g,list_mk_comb(h,[hd a;replace(el 1 a)1792;replace(el 2 a)1472;el 3 a])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[el 1 a;el 2 a] THEN BETA_TAC THEN
  CONJ_TAC THENL[REWRITE_TAC[row] THEN GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS_SCALAR_FULL_ROW];ALL_TAC] THEN
  CONJ_TAC THENL[REWRITE_TAC[row] THEN GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS_NATIVE_TABLE_FIELDS];ACCEPT_TAC(MP th(ASSUME g))]));;
