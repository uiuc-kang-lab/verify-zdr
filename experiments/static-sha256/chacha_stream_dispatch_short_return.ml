let chacha20_stream_dispatch_input = new_definition
 `chacha20_stream_dispatch_input pc core v dst n plain s <=>
    aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
    chacha20_words_at core v s /\ chacha20_stream_bytes dst n plain s`;;

let CANDIDATE_CHACHA20_STREAM_DISPATCH_SHORT_INPUT =
  let run=CANDIDATE_CHACHA20_STREAM_DISPATCH_SHORT in let frame=chacha20_run_frame run in
  let writes=`[(word_add sp (word 8):int64,24);(word_sub sp (word 176),176)]` in
  let code=dalek_framed_read frame [] writes `memory :> bytes(p:int64,span)` `span:num` in
  let words=INST[`core:int64`,`base:int64`] (SPEC_ALL(chacha20_bulk_stable_words frame [] writes)) in
  let text=SPEC_ALL(chacha20_stream_bytes_stable run [] writes `dst:int64` `n:num`) in
  let text=INST[`plain:num->byte`,`text:num->byte`] text in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_dispatch_input pc core v dst n plain s /\ action s t ==> chacha20_stream_dispatch_input pc core v dst n plain t` in
  let stable=GEN_ALL(prove(mk_imp(`chacha20_stream_geometry pc sp core dst n`,goal),
    REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS;chacha20_stream_dispatch_input;CHACHA20_STREAM_WRAPPER_IMAGE;SNOW_STREAM_BLOCK_IMAGE] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    chacha20_stream_read_slot code `word pc:int64` `908` THEN chacha20_stream_read_slot code `word 0xb44118:int64` `576` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC words THEN ANTS_TAC THENL [REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
       DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MP_TAC text THEN ANTS_TAC THENL [REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
       DISCH_THEN(MP_TAC o SPECL [`s:armstate`;`t:armstate`]) THEN ASM_REWRITE_TAC[]]])) in
  chacha20_apply_stable run stable;;

let chacha20_stream_dispatch_short_return bound finalblock =
  let left=SPEC_ALL CANDIDATE_CHACHA20_STREAM_DISPATCH_SHORT_INPUT
  and right=INST[`word n:int64`,`amount:int64`;`n:num`,`len:num`;`dst:int64`,`base:int64`] (SPEC_ALL finalblock) in
  let guard=subst[bound,`limit:num`] `pc=0xb44cd4 /\ 0<n /\ n<limit /\ chacha20_stream_geometry pc sp core dst n` in
  let framed(g,tac)=TAC_PROOF((["",ASSUME guard],g),tac) in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN SUBGOAL_THEN `n<64 /\ n<2 EXP 63` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    let mask=REWRITE_RULE[MULT_CLAUSES;ADD_CLAUSES](SPECL [`0`;`n:num`] CHACHA20_STREAM_PREFIX_OFFSET) in
    MP_TAC mask THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_SIMP_TAC[CHACHA20_STREAM_MASK63;VAL_WORD;DIMINDEX_64;MOD_LT;WORD_ADD_0;ARITH_RULE `n<64 ==> n<2 EXP 64`] THEN NO_TAC;NONOVERLAPPING_TAC])) in
  let left=ready left and right=ready right in let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
     [BETA_TAC THEN REWRITE_TAC[chacha20_stream_dispatch_input] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC right]) in
  GEN_ALL(DISCH guard(REWRITE_RULE[chacha20_stream_dispatch_input] (MATCH_MP ENSURES_TRANS (CONJ left at))));;
let CANDIDATE_CHACHA20_STREAM_DISPATCH_SHORT_RETURN =
 chacha20_stream_dispatch_short_return (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL))))) CANDIDATE_CHACHA20_STREAM_FINAL_BLOCK;;
