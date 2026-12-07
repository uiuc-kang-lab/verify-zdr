let CHACHA20_STREAM_PREFIX_OFFSET =
  let top=CONV_RULE(DEPTH_CONV NUM_RED_CONV) (ISPECL [`w:int64`;`63`] (CONJUNCT1 WORD_AND_MASK_WORD)) in
  let split=prove
   (`!x:int64. word_and x (word 0x7fffffffffffffc0) =
       word_sub (word_and x (word 0x7fffffffffffffff)) (word_and x (word 63))`,
    GEN_TAC THEN CONV_TAC WORD_BLAST) in
  prove
   (`!q r. 64*q+r<2 EXP 63 /\ r<64 ==>
      word_and (word(64*q+r):int64) (word 0x7fffffffffffffc0)=word(64*q)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[split;top;CHACHA20_STREAM_MASK63;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;MOD_MULT_ADD;ARITH_RULE `x<2 EXP 63 ==> x<2 EXP 64`;
      ARITH_RULE `x<2 EXP 63 ==> x<9223372036854775808`] THEN
    REWRITE_TAC[WORD_ADD;WORD_RULE `word_sub (word_add x y) y:int64=x`]);;

let chacha20_stream_prefix_blocks = new_definition
 `chacha20_stream_prefix_blocks dst q rows s <=>
    !j. j<q ==> chacha20_words_at (chacha20_bulk_address dst j) (rows j) s`;;

let chacha20_stream_mixed_from early bound finalblock =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  let tail=`chacha20_bulk_address dst q` and amount=`64*q+r` in
  let left=chacha20_apply_stable early
   (chacha20_stream_bytes_stable early [SOME_FLAGS]
      `[(sp:int64,96);(word_sub sp (word 176),176);(dst,64*q);(word_add core (word 48),4)]` `out:int64` `r:num`) in
  let left=INST[tail,`out:int64`;`plain:num->byte`,`text:num->byte`] (SPEC_ALL left) in
  let late=INST[`out:int64`,`dst:int64`;`dst:int64`,`base:int64`;mk_comb(`word:num->int64`,amount),`amount:int64`;`r:num`,`len:num`;mk_comb(mk_comb(`chacha20_advance`,`q:num`),v),v] (SPEC_ALL finalblock) in
  let frame=chacha20_run_frame late in
  let writes=`[(word_sub sp (word 16):int64,16);(word_add core (word 48):int64,4);(word_add core (word 64),64);
              (out:int64,r:num);(word_add core (word 128),1)]` in
  let keep=SPEC_ALL(chacha20_bulk_stable_words frame [SOME_FLAGS] writes) in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
    `!s t. chacha20_stream_prefix_blocks dst q rows s /\ action s t ==> chacha20_stream_prefix_blocks dst q rows t` in
  let layout=dalek_region_layout writes `[(dst:int64,64*q)]` in
  let stable=GEN_ALL(prove(mk_imp(layout,goal),REWRITE_TAC[chacha20_stream_prefix_blocks;ALL;ALLPAIRS] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(INST[`chacha20_bulk_address dst j`,`base:int64`] keep) THEN ANTS_TAC THENL
      [REWRITE_TAC[chacha20_bulk_address;ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
       DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]])) in
  let all=SPEC_ALL(chacha20_apply_stable late stable) in
  let rows=`\j. chacha20_xor (msg j) (chacha20_block (chacha20_advance j v))` in
  let right=INST[tail,`out:int64`;rows,mk_var("rows",type_of rows)] all in
  let guard=subst[bound,`limit:num`] `pc=0xb44cd4 /\ 0<q /\ 0<r /\ r<limit /\ 64*q+r<2 EXP 63 /\
    ((64*q+r)+63) DIV 64<=2 EXP 32-1-val(chacha20_counter v) /\ chacha20_stream_geometry pc sp core dst (64*q+r)` in
  let framed (goal,tac)=TAC_PROOF((["",ASSUME guard],goal),tac) in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN
    REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS;chacha20_bulk_address] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN SUBGOAL_THEN `r<64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `word_and (word(64*q+r):int64) (word 63)=word r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CHACHA20_STREAM_MASK63;VAL_WORD;DIMINDEX_64;MOD_LT;MOD_MULT_ADD;ARITH_RULE `x<2 EXP 63 ==> x<2 EXP 64`];ALL_TAC] THEN
    SUBGOAL_THEN `word_and (word(64*q+r):int64) (word 0x7fffffffffffffc0)=word(64*q)` (fun th->REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC CHACHA20_STREAM_PREFIX_OFFSET THEN ASM_REWRITE_TAC[];ALL_TAC] THEN REPEAT CONJ_TAC THEN
    FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_ARITH_TAC THEN NO_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC])) in
  let left=ready left and right=ready right in let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
    [BETA_TAC THEN REWRITE_TAC[chacha20_stream_prefix_blocks] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
     ACCEPT_TAC right]) in
  GEN_ALL(DISCH guard(REWRITE_RULE[chacha20_stream_prefix_blocks;CHACHA20_COUNTER_ADVANCE;WORD_ADD_ASSOC;GSYM WORD_ADD]
        (MATCH_MP ENSURES_TRANS (CONJ left at))));;

let chacha20_stream_mixed_return = chacha20_stream_mixed_from CANDIDATE_CHACHA20_STREAM_BULK_PREFIX;;

let CANDIDATE_CHACHA20_STREAM_MIXED =
 chacha20_stream_mixed_return (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL))))) CANDIDATE_CHACHA20_STREAM_FINAL_BLOCK;;
