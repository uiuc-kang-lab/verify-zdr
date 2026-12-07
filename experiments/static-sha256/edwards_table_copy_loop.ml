let edwards_copy_buffer = new_definition(mk_iff(list_mk_comb(
 mk_var("edwards_copy_buffer",`:(num->int64)->num->armstate->bool`),[`f:num->int64`;`m:num`;`s:armstate`]),
 edwards_copy_registers `f:num->int64` `m:num`));;
let edwards_copy_head = new_definition
 `edwards_copy_head pc src dst lr f i s <=>
   edwards_copy_keep pc src dst lr f i s /\ read PC s=word(pc+if i<18 then 304 else 344) /\
   read X1 s=word_add src (word(64*(i+1))) /\ read X3 s=word_add dst (word(64*i)) /\
   read X2 s=edwards_copy_counter i /\ edwards_copy_buffer f (8*i+2) s`;;
let EDWARDS_COPY_NORMALIZE tm =
 if type_of tm = `:num` && is_comb tm && mem (fst(dest_const(fst(strip_comb tm)))) ["+";"*";"SUC"] then
   CHANGED_CONV(REWRITE_CONV[ADD1] THENC NUM_NORMALIZE_CONV)tm else failwith "numeric address";;
let edwards_copy_norm = REWRITE_CONV[WORD_ADD_ASSOC_CONSTS;WORD_ADD_0] THENC DEPTH_CONV EDWARDS_COPY_NORMALIZE;;
let EDWARDS_COPY_SOURCE_BLOCK =
 let p=`word_add src (word(64*(i+1))):int64` and f=`f:num->int64` and start=`8*i+2+8` in
 GEN_ALL (prove(mk_imp(`i<18 /\ edwards_copy_words src 160 f s`,edwards_copy_cells p 2 f start 8),
  REWRITE_TAC[edwards_copy_words] THEN STRIP_TAC THEN
  MAP_EVERY(fun j->let k=edwards_copy_index start j in let g=mk_binary "<"(k,`160`) in
    let v=MP(SPEC k(ASSUME `!k. k<160 ==> read(memory :> bytes64(word_add src (word(8*k)))) s=(f:num->int64) k`))
      (MP(prove(mk_imp(`i<18`,g),ARITH_TAC))(ASSUME `i<18`)) in ASSUME_TAC(CONV_RULE edwards_copy_norm v))(0--7) THEN
  CONV_TAC edwards_copy_norm THEN ASM_REWRITE_TAC[]));;
let EDWARDS_COPY_PREFIX_EXTEND =
 let ptr=`word_add dst (word(64*i)):int64` and f=`f:num->int64` and start=`8*i+2` in
 GEN_ALL(prove(mk_imp(mk_conj(`edwards_copy_words dst (8*i+2) f s`,edwards_copy_cells ptr 2 f start 8),
   `edwards_copy_words dst (8*SUC i+2) f s`),
  REWRITE_TAC[edwards_copy_words] THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `k<8*i+2` THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
  let cases=list_mk_disj(map(fun j->mk_eq(`k:num`,edwards_copy_index start j))(0--7)) in
  SUBGOAL_THEN cases MP_TAC THENL[ASM_ARITH_TAC;DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)] THEN
  ASSUM_LIST(fun hs->let cells=map(CONV_RULE edwards_copy_norm)hs in
    ASM_REWRITE_TAC[] THEN CONV_TAC edwards_copy_norm THEN REWRITE_TAC cells)));;
let CANDIDATE_EDWARDS_COPY1280_NEXT =
 let p=`word_add src (word(64*(i+1))):int64` and d=`word_add dst (word(64*i)):int64` in
 let spec=INST[p,`src:int64`;d,`dst:int64`;`8*i+2`,`m:num`] (SPEC_ALL CANDIDATE_EDWARDS_COPY1280_BLOCK) in
 let spec=REWRITE_RULE[WORD_ADD_ASSOC_CONSTS] spec in
 let domain=SPEC_ALL EDWARDS_COPY_WORD_DOMAIN in let guard,_=dest_imp(concl domain) in
 let sub=prove(mk_imp(guard,fst(dest_imp(concl spec))),STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN NONOVERLAPPING_TAC) in
 let step=MP spec (MP sub(ASSUME guard)) and stable=MP domain(ASSUME guard) in
 let run=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable step)) in
 let h,parts=strip_comb(concl run) in
 let q=`edwards_copy_head pc src dst lr f (SUC i)` in let frame=edwards_copy_all_frame in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd parts;`edwards_copy_head pc src dst lr f i`;q;frame])),
 STRIP_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[el 1 parts;el 2 parts] THEN CONJ_TAC THENL
 [REWRITE_TAC[edwards_copy_head;edwards_copy_keep;edwards_copy_static;edwards_copy_buffer] THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (let th=INST[`x:armstate`,`s:armstate`](SPEC_ALL EDWARDS_COPY_SOURCE_BLOCK) in
  let v=MP th (CONJ(ASSUME`i<18`)(ASSUME`edwards_copy_words src 160 f x`)) in
  CONV_TAC edwards_copy_norm THEN REWRITE_TAC[CONV_RULE edwards_copy_norm v]);ALL_TAC] THEN
 CONJ_TAC THENL
 [REWRITE_TAC[edwards_copy_head;edwards_copy_keep;edwards_copy_buffer] THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `edwards_copy_words dst (8*SUC i+2) f x` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[WORD_ADD_ASSOC_CONSTS](SPEC_ALL EDWARDS_COPY_PREFIX_EXTEND)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASSUM_LIST(fun hs->let hs=map(CONV_RULE edwards_copy_norm)hs in CONV_TAC edwards_copy_norm THEN REWRITE_TAC hs);
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(el 3 parts) THEN CONJ_TAC THENL
   [REWRITE_TAC[SOME_FLAGS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN SUBSUMED_MAYCHANGE_TAC;
    ACCEPT_TAC run]]));;
