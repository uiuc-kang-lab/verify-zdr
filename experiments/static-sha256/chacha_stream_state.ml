(* The first 64 core bytes retain the input key and nonce, with the counter
   advanced by ceil(length/64). A nonzero cursor points inside the full last
   generated block in the cache, suitable for the next stream call. *)
let chacha20_stream_final_cache run =
  let frame=chacha20_run_frame run in
  let writes=`[(dst:int64,len:num);(word_add core (word 128):int64,1)]` in
  let v=mk_var("cached",fst(dest_fun_ty(type_of `chacha20_block`))) in
  let p=`word_add core (word 64):int64` in
  let keep=INST[p,`base:int64`] (SPEC_ALL(chacha20_bulk_stable_words frame [SOME_FLAGS] writes)) in
  let layout=fst(dest_imp(concl keep)) in
  let stable=GEN_ALL(DISCH layout(GENL [`s:armstate`;`t:armstate`] (SPEC v (MP keep(ASSUME layout))))) in
  chacha20_apply_stable run stable;;

let chacha20_stream_cached_final_block bound xor =
  let full=chacha20_stream_final_cache xor in
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_block`))) in
  chacha20_stream_finish_block bound
   (INST[mk_comb(`chacha20_block`,v),mk_var("cached",type_of v)] (SPEC_ALL full));;

let CANDIDATE_CHACHA20_STREAM_FINAL_BLOCK_CACHE =
  chacha20_stream_cached_final_block (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL))))) CANDIDATE_CHACHA20_STREAM_FINAL_XOR;;

let CANDIDATE_CHACHA20_STREAM_MIXED_CACHE =
  chacha20_stream_mixed_from CANDIDATE_CHACHA20_STREAM_BULK_PREFIX
    (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL))))) CANDIDATE_CHACHA20_STREAM_FINAL_BLOCK_CACHE;;

let chacha20_stream_short_cache bound =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_block`))) in
  let cache=mk_comb(`chacha20_block`,v) in let key=mk_comb(`chacha20_stream_block_byte`,cache) in
  let left=INST[`plain:num->byte`,`text:num->byte`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_SHORT_SOURCE)
  and right=INST[`word len:int64`,`amount:int64`;`word 0:int64`,`prefix:int64`;key,`key:num->byte`;
      cache,mk_var("cached",type_of v);`word_add (chacha20_counter v) (word 1)`,`ctr:int32`]
    (SPEC_ALL(chacha20_stream_final_cache CANDIDATE_CHACHA20_STREAM_FINAL_XOR)) in
  let guard=subst[bound,`limit:num`] `pc=0xb44cd4 /\ 0<len /\ len<limit /\ val(chacha20_counter v)<2 EXP 32-1 /\
                                      chacha20_stream_geometry pc sp core dst len` in
  let framed(g,tac)=TAC_PROOF((["",ASSUME guard],g),tac) in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN SUBGOAL_THEN `len<64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_SIMP_TAC[CHACHA20_STREAM_MASK63;VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `len<64 ==> len<2 EXP 64`] THEN NO_TAC;NONOVERLAPPING_TAC])) in
  let left=ready left and right=REWRITE_RULE[WORD_SUB_0](ready right) in
  let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
    [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CHACHA20_STREAM_BLOCK_PREFIX_BYTES THEN
     ASM_REWRITE_TAC[] THEN UNDISCH_TAC guard THEN ARITH_TAC;ACCEPT_TAC right]) in
  GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS (CONJ left at)));;

let CANDIDATE_CHACHA20_STREAM_SHORT_CACHE =
 chacha20_stream_short_cache (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL)))));;

let CANDIDATE_CHACHA20_STREAM_APPLY_CACHE = chacha20_stream_length_return
 (chacha20_stream_cases ~keep_cache:true (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL))))) false
   CANDIDATE_CHACHA20_STREAM_EMPTY_COUNTER CANDIDATE_CHACHA20_STREAM_FULL_BLOCKS CANDIDATE_CHACHA20_STREAM_SHORT_CACHE CANDIDATE_CHACHA20_STREAM_MIXED_CACHE);;

let chacha20_stream_fixed_return fresh =
  let run=SPEC_ALL fresh in let frame=chacha20_run_frame run in
  let writes=`[(sp:int64,96);(word_sub sp (word 176),176);(word_sub sp (word 16),16);
    (word_add core (word 48),4);(word_add core (word 64),64);(word_add core (word 128),1);
    (dst,64*(n DIV 64));(chacha20_bulk_address dst (n DIV 64),n MOD 64)]` in
  let mapping=[`out:int64`,`chacha20_bulk_address dst (n DIV 64)`;`q:num`,`n DIV 64`;`r:num`,`n MOD 64`] in
  let same=INST(map (fun (x,y)->y,x) mapping)
    (dalek_framed_read (subst mapping frame) [SOME_FLAGS] (subst mapping writes) `memory :> bytes32(p:int64)` `4`) in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_fixed_words core v s /\ action s t ==> chacha20_stream_fixed_words core v t` in
  let guard,old=dest_imp(concl run) in let framed(g,tac)=TAC_PROOF((["",ASSUME guard],g),tac) in
  let stable=framed(goal,FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS;chacha20_stream_fixed_words] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN MP_TAC(SPEC `n:num` CHACHA20_STREAM_DECOMPOSE) THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY (fun i->let a=if i=0 then `core:int64` else mk_binop `word_add:int64->int64->int64` `core:int64` (mk_comb(`word:num->int64`,mk_small_numeral(4*i))) in
      MP_TAC(INST[a,`p:int64`] same) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[ALL;ALLPAIRS;chacha20_bulk_address] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC])
       ((0--11)@(13--15)) THEN ASM_REWRITE_TAC[]) in
  let rich=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ stable (MP run(ASSUME guard)))) in
  let h,a=strip_comb old and _,b=strip_comb(concl rich) in
  let s=`s:armstate` in
  let post=mk_abs(s,mk_conj(mk_comb(el 2 a,s),`chacha20_words_at core (chacha20_advance ((n+63) DIV 64) v) s`)) in
  GEN_ALL(DISCH guard(framed(list_mk_comb(h,[hd a;el 1 a;post;el 3 a]),
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [el 1 b;el 2 b] THEN
    REPEAT CONJ_TAC THENL
     [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[CHACHA20_STREAM_FIXED_COUNTER];
      BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[CHACHA20_STREAM_FIXED_COUNTER;CHACHA20_STREAM_FIXED_ADVANCE;CHACHA20_COUNTER_ADVANCE];
      ACCEPT_TAC rich])));;

let CANDIDATE_CHACHA20_STREAM_FRESH_STATE = chacha20_stream_fixed_return CANDIDATE_CHACHA20_STREAM_APPLY_FRESH;;

let CANDIDATE_CHACHA20_STREAM_APPLY_STATE = chacha20_stream_fixed_return CANDIDATE_CHACHA20_STREAM_APPLY_CACHE;;
