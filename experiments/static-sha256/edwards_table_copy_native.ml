let CANDIDATE_EDWARDS_COPY1280_EIGHTEEN =
 let guard=`nonoverlapping(dst:int64,1280)(word pc,396) /\ nonoverlapping(dst,1280)(src,1280)` in
 let make p q=list_mk_comb(`ensures:(armstate->armstate->bool)->(armstate->bool)->(armstate->bool)->(armstate->armstate->bool)->bool`,
   [`arm`;p;q;edwards_copy_all_frame]) in
 let head n=list_mk_comb(`edwards_copy_head`,[`pc:num`;`src:int64`;`dst:int64`;`lr:int64`;`f:num->int64`;n]) in
 GEN_ALL(prove(mk_imp(guard,make(head `0`)(head `18`)),
  STRIP_TAC THEN SUBGOAL_THEN(mk_forall(`i:num`,mk_imp(`i<18`,make(head `0`)(head `SUC i`)))) MP_TAC THENL
   [INDUCT_TAC THEN DISCH_TAC THENL[MATCH_MP_TAC(SPEC_ALL CANDIDATE_EDWARDS_COPY1280_NEXT) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC(head `SUC i`) THEN CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `SUC i<18 ==> i<18`];MATCH_MP_TAC(SPEC_ALL CANDIDATE_EDWARDS_COPY1280_NEXT) THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `17`) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]]));;
let edwards_copy_input = new_definition
 `edwards_copy_input pc src dst lr f s <=>
   aligned_bytes_loaded s (word pc) candidate_edwards_long_memcpy_mc /\ read X0 s=dst /\ read X30 s=lr /\
   edwards_copy_words src 160 f s`;;
let edwards_copy_finish = new_definition
 `edwards_copy_finish dst f s <=> read X0 s=dst /\ edwards_copy_words dst 146 f s`;;
let EDWARDS_COPY1280_ENDPOINTS =
 let frame th=rand(snd(dest_imp(concl(SPEC_ALL th)))) in
 let entry=frame CANDIDATE_EDWARDS_COPY1280_SETUP and last=frame CANDIDATE_EDWARDS_COPY1280_TAIL in
 let guard=`nonoverlapping(dst:int64,1280)(word pc,396) /\ nonoverlapping(dst,1280)(src,1280)` in
 let stable fr defs writes pred entry =
  let cell=dalek_framed_read fr defs writes `memory :> bytes64 p` `8` in
  let bulk=dalek_framed_read fr defs writes `memory :> bytes(p:int64,396)` `396` in
  let n=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_edwards_long_memcpy_mc) in
  let registers=if entry then [`X0`;`X30`] else [`X0`] in
  let p=if entry then `src:int64` else `dst:int64` in
  let g=vsubst[pred,`D:armstate->bool`;fr,`frame:armstate->armstate->bool`]
    `!s t:armstate. D s /\ frame s t ==> D t` in
  GEN_ALL(prove(mk_imp(guard,g),STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[edwards_copy_input;edwards_copy_finish;DALEK_CODE_AS_MEMORY;n] THEN STRIP_TAC THEN
    MAP_EVERY(fun r->MP_TAC(edwards_copy_read_reg fr defs r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)registers THEN
    (if entry then MP_TAC(INST[`word pc:int64`,`p:int64`]bulk) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;DISCH_TAC] else ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[edwards_copy_words] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(INST[vsubst[p,`q:int64`] `word_add q (word(8*k)):int64`,`p:int64`]cell) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[edwards_copy_words]])) in
 stable entry [SOME_FLAGS] `[(dst:int64,16)]` `edwards_copy_input pc src dst lr f` true,
 stable last [] `[(word_add dst (word 1168):int64,112)]` `edwards_copy_finish dst f` false;;
let EDWARDS_COPY_FINAL_CELLS =
 let cells=edwards_copy_cells `dst:int64` 146 `f:num->int64` `146` 14 in
 GEN_ALL(prove(mk_imp(mk_conj(`edwards_copy_words dst 146 f s`,cells),`edwards_copy_words dst 160 f s`),
  REWRITE_TAC[edwards_copy_words;ARITH] THEN REPEAT STRIP_TAC THEN ASM_CASES_TAC `k<146` THENL
   [ASM_SIMP_TAC[];ALL_TAC] THEN
  let d=`k-146` in
  let small=list_mk_disj(map(fun j->mk_eq(`n:num`,mk_small_numeral j))(0--13)) in
  let lemma=prove(mk_forall(`n:num`,mk_imp(`n<14`,small)),CONV_TAC EXPAND_CASES_CONV) in
  SUBGOAL_THEN `k=146+(k-146) /\ k-146<14` STRIP_ASSUME_TAC THENL[ASM_ARITH_TAC;ALL_TAC] THEN
  (MP_TAC(MP(SPEC d lemma)(ASSUME`k-146<14`)) THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (fun sel->
    let numk=CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[sel](ASSUME`k=146+(k-146)`)) in SUBST1_TAC numk)) THEN
   ASM_REWRITE_TAC[ARITH])));;
let CANDIDATE_EDWARDS_COPY1280_NATIVE =
 let guard=`aligned 16 dst /\ nonoverlapping(dst:int64,1280)(word pc,396) /\ nonoverlapping(dst,1280)(src,1280)` in
 let use th=let th=SPEC_ALL th in MP th(MP(prove(mk_imp(guard,fst(dest_imp(concl th))),
  STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC]))(ASSUME guard)) in
 let first=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(use(fst EDWARDS_COPY1280_ENDPOINTS))(use CANDIDATE_EDWARDS_COPY1280_SETUP)))
 and loop=use CANDIDATE_EDWARDS_COPY1280_EIGHTEEN
 and tail=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(use(snd EDWARDS_COPY1280_ENDPOINTS))(use CANDIDATE_EDWARDS_COPY1280_TAIL))) in
 let h,r=strip_comb(concl first) and _,l=strip_comb(concl loop) and _,e=strip_comb(concl tail) in
 let pre=`\s. edwards_copy_input pc src dst lr f s /\ read PC s=word pc /\ read X1 s=src /\ read X2 s=word 1280`
 and post=`\s. read PC s=lr /\ read X0 s=dst /\ edwards_copy_words dst 160 f s` in
 let adapt th from' into proofpre proofpost =
   let _,a=strip_comb(concl th) in MP(prove(mk_imp(guard,list_mk_comb(h,[hd a;from';into;el 3 a])),
    DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[el 1 a;el 2 a] THEN BETA_TAC THEN
    CONJ_TAC THENL [proofpre;CONJ_TAC THENL[proofpost;ACCEPT_TAC th]]))(ASSUME guard) in
 let defs=[edwards_copy_head;edwards_copy_keep;edwards_copy_static;edwards_copy_input;edwards_copy_finish;
           edwards_copy_buffer;edwards_copy_counter;ARITH;WORD_ADD_0] in
 let first=adapt first pre (el 1 l)
  (GEN_TAC THEN REWRITE_TAC[edwards_copy_input;edwards_copy_words;ARITH] THEN STRIP_TAC THEN
   ASM_SIMP_TAC[ARITH;WORD_ADD_0] THEN
   (let words=ASSUME `!k. k<160 ==> read(memory :> bytes64(word_add src (word(8*k)))) (x:armstate)=(f:num->int64) k` in
    MAP_EVERY(fun j->let at=SPEC(mk_small_numeral j)words in
      ASSUME_TAC(REWRITE_RULE[ARITH;WORD_ADD_0](MP at(EQT_ELIM(NUM_REDUCE_CONV(lhand(concl at)))))))(0--9)) THEN ASM_REWRITE_TAC[])
  (GEN_TAC THEN REWRITE_TAC defs THEN STRIP_TAC THEN ASM_REWRITE_TAC[WORD_SUB_0;ARITH] THEN
   CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
   REWRITE_TAC[edwards_copy_words] THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN ASM_REWRITE_TAC[ARITH;WORD_ADD_0]) in
 let tail=adapt tail (el 2 l) post
  (GEN_TAC THEN REWRITE_TAC defs THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   FIRST_ASSUM(fun t->let x=REWRITE_RULE[edwards_copy_words]t in if is_forall(concl x) then
    MAP_EVERY(fun j->ASSUME_TAC(REWRITE_RULE[ARITH](MP(SPEC (mk_small_numeral j)x)
       (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl(SPEC(mk_small_numeral j)x))))))))(152--159) else failwith "source") THEN
   ASM_REWRITE_TAC[ARITH])
  (GEN_TAC THEN REWRITE_TAC[edwards_copy_finish] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC(SPEC_ALL EDWARDS_COPY_FINAL_CELLS) THEN ASM_REWRITE_TAC[ARITH]) in
 let joined=MATCH_MP ENSURES_TRANS(CONJ(MATCH_MP ENSURES_TRANS(CONJ first loop))tail) in
 let _,a=strip_comb(concl joined) in GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd r;pre;post;edwards_copy_all_frame])),
  STRIP_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(el 3 a) THEN CONJ_TAC THENL
   [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC;
    ACCEPT_TAC joined]));;
