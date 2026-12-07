(* Linked LookupTable::from from its public entry through its real return. *)
let CANDIDATE_EDWARDS_TABLE_NATIVE =
 let p=`(x,y,z,w):(num->num)#(num->num)#(num->num)#(num->num)` and s=`s:armstate` in
 let guard=mk_conj(`edwards_table_geometry pc sp deep point out`,mk_comb(`edwards_table_extended_ok`,p)) in
 let ctx=ASSUME guard and frame=vsubst[`deep:int64`,`low:int64`]edwards_table_work_frame in
 let first=INST[`word_add deep (word 352):int64`,`low:int64`;`w:num->num`,`t:num->num`](SPEC_ALL CANDIDATE_EDWARDS_TABLE_INITIAL_LIVE)
 and loop=SPEC_ALL CANDIDATE_EDWARDS_TABLE_SEVEN
 and last=INST[mk_comb(`edwards_table_flat`,p),`f:num->int64`](SPEC_ALL CANDIDATE_EDWARDS_TABLE_OUTPUT) in
 let bounds=REWRITE_RULE[edwards_table_extended_ok](CONJUNCT2 ctx) in
 let guarded th=MP th(MP(prove(mk_imp(guard,fst(dest_imp(concl th))),
  DISCH_TAC THEN MP_TAC ctx THEN REWRITE_TAC[edwards_table_geometry;edwards_table_extended_ok;ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ALIGNED_WORD_TAC THEN NO_TAC;
    GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `i:num`bounds) THEN ASM_ARITH_TAC;
    NONOVERLAPPING_TAC THEN NO_TAC;ALL_TAC]))ctx) in
 let widen t=let h,r=strip_comb(concl t) in MP(prove(mk_imp(guard,list_mk_comb(h,[hd r;el 1 r;el 2 r;frame])),
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(el 3 r) THEN CONJ_TAC THENL
   [REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC t]))ctx in
 let stable=guarded(INST[`deep:int64`,`low:int64`](SPEC_ALL EDWARDS_TABLE_DOMAIN_STABLE)) in
 let start=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable(widen(guarded first))))
 and body=MP loop ctx and ret=widen(guarded last) in
 let stitch prior next bridge=let _,a=strip_comb(concl prior) and h,b=strip_comb(concl next) in
  let compatible=MP(prove(mk_imp(guard,list_mk_comb(h,[hd b;el 2 a;el 2 b;el 3 b])),DISCH_TAC THEN
   MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL[BETA_TAC THEN bridge;ACCEPT_TAC next]))ctx in
  MATCH_MP ENSURES_TRANS(CONJ prior compatible) in
 let half=stitch start body (REWRITE_TAC[edwards_table_live_ctx;ARITH] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EDWARDS_TABLE_INITIAL_PREFIX THEN ASM_REWRITE_TAC[]) in
 let joined=stitch half ret (REWRITE_TAC[edwards_table_live_ctx;edwards_table_private_ctx;edwards_table_domain;edwards_table_mul_data;
    edwards_table_return_ctx;edwards_table_transfer;ARITH] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EDWARDS_TABLE_FLAT THEN ASM_REWRITE_TAC[]) in
 let h,r=strip_comb(concl joined) in
 let idempot=prove(mk_eq(list_mk_comb(fst(strip_comb(el 3 r)),[frame;frame]),frame),
   REWRITE_TAC dalek_power_abi THEN MAYCHANGE_IDEMPOT_TAC) in
 let compact=REWRITE_RULE[idempot]joined in
 let pre=mk_abs(s,list_mk_conj[`read PC s=word pc /\ read SP s=word_add sp (word 1888) /\ read X0 s=point /\ read X8 s=out`;
   list_mk_comb(`edwards_table_domain`,[`pc:num`;`point:int64`;p;s]);edwards_save_arguments edwards_table_slots]) in
 let post=mk_abs(s,list_mk_conj[`read PC s=lr /\ read SP s=word_add sp (word 1888) /\ read X0 s=out`;
  edwards_save_arguments edwards_table_slots;`edwards_copy_words out 160 (edwards_table_flat (x,y,z,w)) s`;
  `edwards_select_table out (\i. edwards_niels_row(edwards_table_rows (x,y,z,w) i)) s`]) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd r;pre;post;frame])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  MAP_EVERY EXISTS_TAC[el 1 r;el 2 r] THEN BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[edwards_table_domain;edwards_table_mul_data;edwards_completed_at] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[edwards_table_received] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EDWARDS_TABLE_FINAL_ROWS THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC compact]));;
