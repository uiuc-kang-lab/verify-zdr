(* Keep the exact signed digits and all eight constructed rows through the
   very first selector and point addition, before X22 and X23 initialize. *)
let edwards_scalar_start_state = new_definition
 `edwards_scalar_start_state sp point digits s <=> edwards_scalar_resident_data sp point digits s /\
   read PC s=word(0xb47268+844) /\ read X20 s=word_add sp (word 1632) /\ read X21 s=word_add sp (word 1792) /\
   edwards_completed_at (word_add sp (word 1632)) (edwards_scalar_rounds point digits 0) s`;;
let edwards_scalar_ready_state = new_definition
 `edwards_scalar_ready_state sp point digits s <=> edwards_scalar_resident_data sp point digits s /\
    read PC s=word(0xb47268+740) /\ read X21 s=word_add sp (word 1472) /\
    read(memory :> bytes128(word 0xad4fc0)) s=word 1 /\ read(memory :> bytes128(word 0xad4fd0)) s=word 0`;;
let CANDIDATE_EDWARDS_SCALAR_FIRST_SEEDED =
 let base=`(x,y,z,w):(num->num)#(num->num)#(num->num)#(num->num)` and pt=`point:(num->num)#(num->num)#(num->num)#(num->num)` in
 let shape=[`word_add deep (word 352):int64`,`selsp:int64`;`word_add deep (word 336):int64`,`bb:int64`;
    `word_add deep (word 224):int64`,`addsp:int64`;`deep:int64`,`low:int64`] in
 let raw=INST((`edwards_scalar_top raw`,`digit:byte`)::shape)(SPEC_ALL CANDIDATE_EDWARDS_SCALAR_FIRST_ADDED_LIVE) in
 let guard=vsubst[base,pt] `edwards_scalar_loop_layout sp deep /\ edwards_table_extended_ok point /\ val(raw:int256)<2 EXP 255` in
 let ctx=ASSUME guard in let ok=MP(prove(mk_imp(guard,fst(dest_imp(concl raw))),
   MP_TAC(SPEC `raw:int256`EDWARDS_SCALAR_TOP_DIGIT) THEN
   REWRITE_TAC[edwards_scalar_loop_layout;edwards_select_layout;ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
   DISCH_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_SIMP_TAC[] THEN NO_TAC;
     ALIGNED_WORD_TAC THEN NO_TAC;REWRITE_TAC[GSYM(ASSUME `word_add deep (word 576):int64=sp`);WORD_ADD_ASSOC_CONSTS;ARITH] THEN NONOVERLAPPING_TAC THEN NO_TAC;
     NONOVERLAPPING_TAC THEN NO_TAC;ASM_ARITH_TAC]))ctx in
 let run=MP raw ok in let h,v=strip_comb(concl run) and f=edwards_scalar_initial_frame in
 let lift=MP(prove(mk_imp(guard,list_mk_comb(h,[hd v;el 1 v;el 2 v;f])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC(el 3 v) THEN CONJ_TAC THENL[REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC run]))ctx in
 let digits=`edwards_scalar_digit_array raw` in let keep=INST[base,pt;digits,`digits:num->byte`](SPEC_ALL EDWARDS_SCALAR_RESIDENT_DATA_STABLE) in
 let framed=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP keep(CONJUNCT1 ctx))lift)) in let _,r=strip_comb(concl framed) in
 let p=vsubst[base,pt] `edwards_scalar_ready_state sp point (edwards_scalar_digit_array raw)` and
 q=vsubst[base,pt] `edwards_scalar_start_state sp point (edwards_scalar_digit_array raw)` in
 let core=GENL[`x:num->num`;`y:num->num`;`z:num->num`;`w:num->num`]
  (prove(mk_imp(guard,list_mk_comb(h,[hd r;p;q;f])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
    MAP_EVERY EXISTS_TAC[el 1 r;el 2 r] THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[edwards_scalar_ready_state;edwards_scalar_resident_data;edwards_scalar_product_code] THEN X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
      FIRST_ASSUM(fun t->let u=SPEC `63` t in if is_imp(concl u) && is_eq(snd(dest_imp(concl u))) then ASSUME_TAC(REWRITE_RULE[edwards_scalar_digit_array;ARITH_RULE `1280+63=1343`](MP u(ARITH_RULE `63<64`))) else failwith "digits") THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[edwards_scalar_start_state;edwards_scalar_rounds;edwards_scalar_digit_array;edwards_scalar_addend;
       edwards_scalar_word_fields;edwards_scalar_identity;ARITH] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ACCEPT_TAC framed])) in
 GEN_ALL(prove(vsubst[f,`fr:armstate->armstate->bool`]
  `!point. edwards_scalar_loop_layout sp deep /\ edwards_table_extended_ok point /\ val(raw:int256)<2 EXP 255 ==>
    ensures arm (edwards_scalar_ready_state sp point (edwards_scalar_digit_array raw))
                (edwards_scalar_start_state sp point (edwards_scalar_digit_array raw)) fr`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MATCH_ACCEPT_TAC core));;
