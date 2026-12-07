let edwards_scalar_fixed_table=INST[`0xb46b08`,`pc:num`;`tabsp:int64`,`sp:int64`;`sp:int64`,`out:int64`;
  `word(0xb47268+48):int64`,`lr:int64`](SPEC_ALL CANDIDATE_EDWARDS_TABLE_ABI);;
(* The native scalar multiplier calls the complete table constructor before
   loading the scalar. Its register and spill context feeds the nibble decoder. *)
let CANDIDATE_EDWARDS_SCALAR_BUILT_TABLE =
 let p=`(x,y,z,w):(num->num)#(num->num)#(num->num)#(num->num)` and s=`s:armstate` in
 let guard=mk_conj(`edwards_scalar_table_geometry sp tabsp deep point seed`,mk_comb(`edwards_table_extended_ok`,p)) in
 let ctx=ASSUME guard in
 let before=INST[`0xb47268`,`pc:num`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_TABLE_CALL) in
 let init=MP before(MP(prove(mk_imp(guard,fst(dest_imp(concl before))),
  REWRITE_TAC[edwards_scalar_table_geometry;edwards_table_geometry;ALL;ALLPAIRS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]))ctx) in
 let table=MP edwards_scalar_fixed_table(CONJ(CONJUNCT1(REWRITE_RULE[edwards_scalar_table_geometry](CONJUNCT1 ctx)))(CONJUNCT2 ctx)) in
 let framed lemma run=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP(SPEC_ALL lemma)(CONJUNCT1 ctx))run)) in
 let first=framed EDWARDS_SCALAR_TABLE_PROLOGUE_DATA init and second=framed EDWARDS_SCALAR_TABLE_LIVE_STABLE table in
 let h,a=strip_comb(concl first) and _,b=strip_comb(concl second) in
 let adapted=MP(prove(mk_imp(guard,list_mk_comb(h,[hd b;el 2 a;el 2 b;el 3 b])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[edwards_scalar_table_live] THEN GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(CONJUNCT1 ctx) THEN REWRITE_TAC[edwards_scalar_table_geometry] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC second]))ctx in
 let joined=MATCH_MP ENSURES_TRANS(CONJ first adapted) in let _,r=strip_comb(concl joined) in
 let pre=mk_abs(s,list_mk_conj[`read PC s=word 0xb47268 /\ read SP s=word_add sp (word 2016) /\
             read X0 s=point /\ read X1 s=seed /\ read X8 s=out`;
   `edwards_scalar_image seed raw s`;list_mk_comb(`edwards_table_domain`,[`0xb46b08`;`point:int64`;p;s]);edwards_save_arguments edwards_scalar_slots]) in
 let post=mk_abs(s,list_mk_conj[`read PC s=word(0xb47268+48) /\ read SP s=sp`;edwards_scalar_live s;
   `edwards_select_table sp (\i. edwards_niels_row(edwards_table_rows (x,y,z,w) i)) s`]) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd r;pre;post;el 3 r])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[el 1 r;el 2 r] THEN BETA_TAC THEN
  CONJ_TAC THENL[REWRITE_TAC[edwards_scalar_image] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL[MP_TAC(CONJUNCT1 ctx) THEN REWRITE_TAC[edwards_scalar_table_geometry] THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC joined]));;
