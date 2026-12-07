(* Carry the four actual field products through the scalar multiplier's RET.
   The product calls preserve all eight spill slots, and the epilogue preserves
   every written field limb. *)
let CANDIDATE_EDWARDS_SCALAR_OUTPUT_RETURN =
 let native=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_OUTPUT_PRODUCTS and ret=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_RET in
 let g,_=dest_imp(concl native) in let guard=mk_conj(g,`aligned 16 (sp:int64)`) and s=`s:armstate` in
 let ctx=ASSUME guard in let first=MP native(CONJUNCT1 ctx) and second=MP ret(CONJUNCT2 ctx) in
 let f=rand(concl first) and r=rand(concl second) in
 let slots=edwards_save_slots edwards_scalar_slots and words=edwards_save_arguments edwards_scalar_slots in
 let save=mk_abs(s,slots) and result=`\s. edwards_completed_at out (edwards_table_extended_limbs(a,b,c,d)) s` in
 let cell=dalek_framed_read f dalek_power_abi `[(out:int64,160);(low,224)]` `memory :> bytes64 p` `8` in
 let stable f d=vsubst[f,`f:armstate->armstate->bool`;d,`D:armstate->bool`]
   `!s t:armstate. D s /\ f s t ==> D t` in
 let ext=[edwards_completed_at;edwards_table_extended_limbs;LET_DEF;LET_END_DEF;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH] in
 let spill=MP(prove(mk_imp(guard,stable f save),BETA_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   MAP_EVERY(fun(_,j)->MP_TAC(INST[edwards_select_offset `sp:int64` j,`p:int64`]cell) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC])edwards_scalar_slots THEN ASM_REWRITE_TAC[]))ctx in
 let final=prove(stable r result,BETA_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
   MP_TAC(edwards_no_memory r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   REWRITE_TAC(ext @ [READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[]) in
 let first=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ spill first)) and second=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ final second)) in
 let h,v=strip_comb(concl first) and _,w=strip_comb(concl second) in
 let adapted=MP(prove(mk_imp(guard,list_mk_comb(h,[hd v;el 2 v;el 2 w;el 3 w])),DISCH_TAC THEN
   MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 w) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC(edwards_scalar_product_code::ext) THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC second]))ctx in
 let joined=MATCH_MP ENSURES_TRANS(CONJ first adapted) in let _,j=strip_comb(concl joined) in
 let pre=mk_abs(s,list_mk_conj[`edwards_scalar_product_code pc s /\ read PC s=word(pc+1468) /\ read SP s=sp /\
   read X19 s=out /\ read X20 s=word_add sp (word 1632) /\ edwards_completed_at (word_add sp (word 1632))(a,b,c,d) s`;slots]) in
 let post=mk_abs(s,list_mk_conj[`read PC s=lr /\ read SP s=word_add sp (word 2016)`;words;mk_comb(result,s);
     `edwards_coordinates(edwards_table_extended_limbs(a,b,c,d))=edwards_extend_completed(edwards_coordinates(a,b,c,d))`]) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd j;pre;post;el 3 j])),DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  MAP_EVERY EXISTS_TAC[el 1 j;el 2 j] THEN BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC(edwards_scalar_product_code::ext) THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL[GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[EDWARDS_TABLE_EXTENDED_VALUE];ACCEPT_TAC joined]));;
