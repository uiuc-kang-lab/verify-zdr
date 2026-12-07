let CANDIDATE_CHACHA20_STREAM_DISPATCH_ALIGNED =
  let left=INST[`0`,`r:num`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_DISPATCH_PREFIX)
  and right=SPEC_ALL CANDIDATE_CHACHA20_STREAM_EXIT_OUTPUT in
  let guard=`pc=0xb44cd4 /\ 0<q /\ 64*q<2 EXP 63 /\ chacha20_stream_geometry pc sp core dst (64*q)` in
  let framed(g,tac)=TAC_PROOF((["",ASSUME guard],g),tac) in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN
    REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS;ADD_CLAUSES;ARITH] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC])) in
  let left=REWRITE_RULE[ADD_CLAUSES] (ready left) and right=ready right in let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
     [BETA_TAC THEN REWRITE_TAC[chacha20_stream_output] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC (REWRITE_RULE[CHACHA20_COUNTER_ADVANCE] (ISPECL [`chacha20_advance q v`;`core:int64`;`s:armstate`] CHACHA20_STREAM_WORDS_COUNTER)) THEN ASM_REWRITE_TAC[];
      ACCEPT_TAC right]) in
  GEN_ALL(DISCH guard(REWRITE_RULE[chacha20_stream_output;chacha20_stream_source;chacha20_stream_block_code]
      (MATCH_MP ENSURES_TRANS (CONJ left at))));;

let chacha20_stream_wrapper_code = new_definition
 `chacha20_stream_wrapper_code pc s <=> aligned_bytes_loaded s (word pc) aead_stream_apply_mc`;;

let CANDIDATE_CHACHA20_STREAM_DISPATCH_ZERO =
  let left=INST[`0`,`n:num`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_DISPATCH_SHORT)
  and right=SPEC_ALL CANDIDATE_CHACHA20_STREAM_ALIGNED_EXIT in
  let guard=`pc=0xb44cd4 /\ chacha20_stream_geometry pc sp core dst 0` in
  let framed(g,tac)=TAC_PROOF((["",ASSUME guard],g),tac) in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS;ARITH] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC])) in
  let frame=chacha20_run_frame left in let writes=`[(word_add sp (word 8):int64,24);(word_sub sp (word 176),176)]` in
  let same=dalek_framed_read frame [] writes `memory :> bytes(p:int64,span)` `span:num` in
  let inv=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_wrapper_code pc s /\ action s t ==> chacha20_stream_wrapper_code pc t` in
  let stable=framed(inv,FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS;chacha20_stream_wrapper_code;CHACHA20_STREAM_WRAPPER_IMAGE] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    chacha20_stream_read_slot same `word pc:int64` `908` THEN ASM_REWRITE_TAC[]) in
  let left=REWRITE_RULE[chacha20_stream_wrapper_code](BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ stable(ready left)))) in
  let right=ready right in let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
     [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC right]) in
  GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS (CONJ left at)));;
