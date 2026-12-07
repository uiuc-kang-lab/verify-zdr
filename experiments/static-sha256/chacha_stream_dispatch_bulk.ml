let CANDIDATE_CHACHA20_STREAM_DISPATCH_FRAME =
  let raw=SPEC_ALL CANDIDATE_CHACHA20_STREAM_DISPATCH in let g,ens=dest_imp(concl raw) in let h,a=strip_comb ens in
  let wide=chacha20_run_frame CANDIDATE_CHACHA20_STREAM_FRESH_BULK in
  GEN_ALL(prove(mk_imp(g,list_mk_comb(h,[hd a;el 1 a;el 2 a;wide])),DISCH_TAC THEN MP_TAC (MP raw (ASSUME g)) THEN
    MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN CONJ_TAC THENL [REPEAT GEN_TAC THEN CONV_TAC TAUT;ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC;REPEAT GEN_TAC THEN CONV_TAC TAUT]));;

let CANDIDATE_CHACHA20_STREAM_DISPATCH_DATA = chacha20_apply_stable
  (chacha20_apply_stable CANDIDATE_CHACHA20_STREAM_DISPATCH_FRAME CANDIDATE_CHACHA20_STREAM_SOURCE_STABLE)
  CANDIDATE_CHACHA20_STREAM_BLOCK_CODE_STABLE;;

let CANDIDATE_CHACHA20_STREAM_DISPATCH_PREFIX =
  let len=`64*q+r` in
  let prefix=INST[len,`n:num`;len,`amount:num`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_DISPATCH_DATA)
  and bulk=INST[len,`amount:num`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_BULK_STATE) in
  let guard=`pc=0xb44cd4 /\ 0<q /\ r<64 /\ 64*q+r<2 EXP 63 /\ chacha20_stream_geometry pc sp core dst (64*q+r)` in
  let assumptions=ASSUME guard in let framed (goal,tac)=TAC_PROOF((["",assumptions],goal),tac) in
  let qr=framed(`(64*q+r) DIV 64=q /\ (64*q+r) MOD 64=r`,FIRST_X_ASSUM MP_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DIV_MULT_ADD;MOD_MULT_ADD;DIV_LT;MOD_LT;ARITH_RULE `~(64=0)`;ADD_CLAUSES]) in
  let rules=CONJUNCTS qr@[chacha20_stream_geometry;chacha20_bulk_geometry;chacha20_stream_source;chacha20_stream_context;
    chacha20_stream_fixed_context;chacha20_stream_block_code;ALLPAIRS;ALL;
    WORD_RULE `word_add (word_sub sp (word 176)) (word 176):int64=sp`;
    WORD_RULE `word_add (word_add sp (word 8)) (word 16):int64=word_add sp (word 24)`;
    WORD_RULE `word_add (word_add sp (word 8)) (word 8):int64=word_add sp (word 16)`] in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC rules THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT STRIP_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    FIRST[ASM_ARITH_TAC THEN NO_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC])) in
  let left=ready prefix and right=ready bulk in let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
    [BETA_TAC THEN REWRITE_TAC rules THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     REPEAT STRIP_TAC THEN FIRST[ASM_MESON_TAC[CHACHA20_STREAM_FIXED_COUNTER];FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];ACCEPT_TAC right]) in
  let run=MATCH_MP ENSURES_TRANS (CONJ left at) in let h,args=strip_comb(concl run) in
  let post=el 2 (snd(strip_comb(snd(dest_imp(concl(SPEC_ALL CANDIDATE_CHACHA20_STREAM_BULK_PREFIX)))))) in
  GEN_ALL(DISCH guard (framed(list_mk_comb(h,[hd args;el 1 args;post;el 3 args]),MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC(el 2 args) THEN CONJ_TAC THENL
     [BETA_TAC THEN REWRITE_TAC rules THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[CHACHA20_STREAM_FIXED_COUNTER;CHACHA20_STREAM_FIXED_ADVANCE;CHACHA20_COUNTER_ADVANCE];
      ACCEPT_TAC run])));;
