let EDWARDS_TABLE_SLOT = prove
 (`!sp k. word_add(word_add sp (word 16))(word(160*k)):int64=word_add sp (word(16+160*k))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]);;
let EDWARDS_TABLE_SLOT_NEXT = prove
 (`!sp k. word_add(word_add sp (word(16+160*k)))(word 160):int64=word_add sp (word(16+160*(k+1)))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `(16+160*k)+160=16+160*(k+1)`]);;
let EDWARDS_TABLE_HEAD_FIELDS = prove
 (`!sp p k s. edwards_table_prefix sp p (k+1) s ==>
    edwards_completed_at (word_add sp (word(16+160*k))) (edwards_table_rows p k) s`,
  let general=prove(`!ptr q s. edwards_native_table_row ptr q s ==> edwards_completed_at ptr q s`,
    REWRITE_TAC[FORALL_PAIR_THM;EDWARDS_NATIVE_TABLE_FIELDS]) in
  REWRITE_TAC[edwards_table_prefix] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC general THEN ASM_SIMP_TAC[ARITH_RULE `k<k+1`]);;
let EDWARDS_TABLE_LOOKUP_COMPONENTS = prove
 (`!q. edwards_table_lookup_ok q ==> !i. i<5 ==> FST q i<2 EXP 53 /\ FST(SND q)i<2 EXP 53 /\ FST(SND(SND q))i<2 EXP 53 /\ SND(SND(SND q))i<2 EXP 53`,
   REWRITE_TAC[FORALL_PAIR_THM;edwards_table_lookup_ok] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_ARITH_TAC);;
let edwards_table_loop_at p k ip =
 let s=`s:armstate` in mk_abs(s,list_mk_conj[edwards_table_live p s;
  vsubst[k,`k:num`;ip,`ip:num`;p,`p:(num->num)#(num->num)#(num->num)#(num->num)`]
   `read PC s=word(pc+ip) /\ read X26 s=word(160*k) /\ edwards_table_prefix sp p (k+1) s`]);;
let CANDIDATE_EDWARDS_TABLE_STEP =
 let p=`(x,y,z,w):(num->num)#(num->num)#(num->num)#(num->num)` in let curr=mk_comb(mk_comb(`edwards_table_rows`,p),`k:num`) in
 let th=INST(([`word_add deep (word 224):int64`,`addsp:int64`;`deep:int64`,`low:int64`;`word_add deep (word 352):int64`,`mulsp:int64`;`w:num->num`,`t:num->num`] @
    map2(fun v n->v,mk_var(n,`:num->num`))(edwards_table_parts curr)["ny";"nm";"nz";"nt"]))(SPEC_ALL CANDIDATE_EDWARDS_TABLE_ITERATION) in
 let guard=mk_conj(`edwards_table_geometry pc sp deep point out /\ k<7`,mk_comb(`edwards_table_extended_ok`,p)) in
 let ctx=ASSUME guard and g=fst(dest_imp(concl th)) in
 let lookup=MP(SPEC p EDWARDS_TABLE_ROWS_OK)(CONJUNCT2 ctx) in
 let bounds=REWRITE_RULE[edwards_table_extended_ok](CONJUNCT2 ctx) and other=MATCH_MP EDWARDS_TABLE_LOOKUP_COMPONENTS(SPEC `k:num`lookup) in
 let evidence=MP(prove(mk_imp(guard,g),DISCH_TAC THEN MP_TAC ctx THEN REWRITE_TAC[edwards_table_geometry;ALL;ALLPAIRS;EDWARDS_TABLE_SLOT;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ALIGNED_WORD_TAC THEN NO_TAC;
     GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `i:num` bounds) THEN MP_TAC(SPEC `i:num` other) THEN ASM_ARITH_TAC;
     NONOVERLAPPING_TAC THEN NO_TAC;ALL_TAC]))ctx in
 let leaf=MP th evidence in let h,r=strip_comb(concl leaf) in let frame=el 3 r in
 let narrow=MP(prove(mk_imp(guard,list_mk_comb(h,[hd r;el 1 r;el 2 r;edwards_table_step_frame])),STRIP_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
   EXISTS_TAC frame THEN CONJ_TAC THENL[REWRITE_TAC(EDWARDS_TABLE_SLOT::EDWARDS_TABLE_SLOT_NEXT::WORD_ADD_ASSOC_CONSTS::ARITH::dalek_power_abi) THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC leaf]))ctx in
 let fst_keep=MP(SPEC_ALL EDWARDS_TABLE_LIVE_STABLE)(CONJUNCT1 ctx)
 and snd_keep=MP(INST[p,`p:(num->num)#(num->num)#(num->num)#(num->num)`](SPEC_ALL EDWARDS_TABLE_PREFIX_STABLE))(CONJUNCT1 ctx) in
 let run=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ snd_keep(BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ fst_keep narrow))))) in
 let _,a=strip_comb(concl run) in let before=edwards_table_loop_at p `k:num` `776` and after=edwards_table_loop_at p `k+1` `if k=6 then 1212 else 776` in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd a;before;after;el 3 a])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
   MAP_EVERY EXISTS_TAC[el 1 a;el 2 a] THEN BETA_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(fun t->ASSUME_TAC(REWRITE_RULE[EDWARDS_TABLE_COMPLETED_COMPONENTS](MATCH_MP EDWARDS_TABLE_HEAD_FIELDS t))) THEN
    EVERY_ASSUM(fun t->try STRIP_ASSUME_TAC(REWRITE_RULE[edwards_table_live_ctx;edwards_table_private_ctx;edwards_table_domain;edwards_table_mul_data;edwards_completed_at]t)
      with Failure _->ALL_TAC) THEN RULE_ASSUM_TAC(REWRITE_RULE[EDWARDS_TABLE_SLOT;WORD_ADD_ASSOC_CONSTS;GSYM ADD_ASSOC;ARITH]) THEN
    ASM_REWRITE_TAC[EDWARDS_TABLE_SLOT;edwards_table_mul_data;WORD_ADD_ASSOC_CONSTS;GSYM ADD_ASSOC;ARITH];ALL_TAC] THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[EDWARDS_TABLE_SLOT;EDWARDS_TABLE_SLOT_NEXT;PAIR;ARITH_RULE `(k+1)+1=k+2`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EDWARDS_TABLE_PREFIX_STEP THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC run]));;
