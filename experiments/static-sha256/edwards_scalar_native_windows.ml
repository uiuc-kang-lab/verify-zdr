(* One true entry-to-selector-preparation execution through the native table
   constructor, all 163 nibble instructions, and the 63-step carry loop. *)
let CANDIDATE_EDWARDS_SCALAR_NATIVE_WINDOWS =
 let s=`s:armstate` in
 let first=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_BUILT_TABLE in
 let g,_=dest_imp(concl first) in let guard=mk_conj(g,`val(raw:int256)<2 EXP 255`) in
 let ctx=ASSUME guard in let geometry=CONJUNCT1(CONJUNCT1 ctx) in
 let rawfirst=MP first(CONJUNCT1 ctx) and second=INST[`0xb47268`,`pc:num`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_WINDOWS_FRAME) in
 let recoder=MP second(MP(prove(mk_imp(guard,fst(dest_imp(concl second))),
   REWRITE_TAC[edwards_scalar_table_geometry;edwards_table_geometry;ALL;ALLPAIRS] THEN STRIP_TAC THEN
   REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC]))ctx) in
 let rows=`\i. edwards_niels_row(edwards_table_rows (x,y,z,w) i)` in
 let keep=MP(INST[rows,`rows:num->num->int64`](SPEC_ALL EDWARDS_SCALAR_WINDOWS_KEEP))geometry in
 let recoder=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ keep recoder)) in
 let h,f=strip_comb(concl rawfirst) and _,r=strip_comb(concl recoder) in
 let adapted=MP(prove(mk_imp(guard,list_mk_comb(h,[hd r;el 2 f;el 2 r;el 3 r])),DISCH_TAC THEN
   MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 r) THEN CONJ_TAC THENL
    [BETA_TAC THEN REWRITE_TAC[edwards_scalar_table_live;edwards_scalar_image] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
     ACCEPT_TAC recoder]))ctx in
 let joined=MATCH_MP ENSURES_TRANS(CONJ rawfirst adapted) in let _,j=strip_comb(concl joined) in
 let post=mk_abs(s,list_mk_conj[`read PC s=word(0xb47268+740) /\ read SP s=sp`;edwards_scalar_live s;
   list_mk_comb(`edwards_select_table`,[`sp:int64`;rows;s]);
   `edwards_window_head 0xb47268 (word_add sp (word 1280))(edwards_scalar_nibble raw) 63 s`;
   `edwards_scalar_windows (word_add sp (word 1280)) raw s`]) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd j;el 1 j;post;el 3 j])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 j) THEN BETA_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC joined]));;
