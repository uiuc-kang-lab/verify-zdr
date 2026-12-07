let CHACHA20_STREAM_BLOCK_PREFIX_BYTES = prove
 (`!p v s n. n<=64 /\ chacha20_words_at p v s ==> chacha20_stream_bytes p n (chacha20_stream_block_byte v) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP CHACHA20_STREAM_BLOCK_BYTES) THEN
  REWRITE_TAC[chacha20_stream_bytes] THEN ASM_MESON_TAC[LTE_TRANS]);;

let chacha20_stream_tail_context = new_definition
 `chacha20_stream_tail_context pc sp core lr ctr s <=>
    aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ read SP s=sp /\ read X19 s=core /\
    read (memory :> bytes64(word_add sp (word 40))) s=lr /\
    read (memory :> bytes32(word_add core (word 48))) s=ctr`;;

let chacha20_stream_tail_context_stable run =
  let frame=chacha20_run_frame run in let writes=`[(dst:int64,len:num)]` in
  let read c n=dalek_framed_read frame [SOME_FLAGS] writes c n in
  let img=read `memory :> bytes(p:int64,span)` `span:num`
  and stack=read `memory :> bytes64(p:int64)` `8` and ctr=read `memory :> bytes32(p:int64)` `4` in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_tail_context pc sp core lr ctr s /\ action s t ==> chacha20_stream_tail_context pc sp core lr ctr t` in
  GEN_ALL(prove(mk_imp(`ALLPAIRS nonoverlapping [(dst:int64,len:num)] [(word pc,908);(sp,96);(core,129)]`,goal),
    REWRITE_TAC[ALL;ALLPAIRS;chacha20_stream_tail_context;CHACHA20_STREAM_WRAPPER_IMAGE] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    chacha20_stream_read_slot img `word pc:int64` `908` THEN chacha20_stream_read_slot stack `word_add sp (word 40):int64` `8` THEN
    chacha20_stream_read_slot ctr `word_add core (word 48):int64` `4` THEN
    MAP_EVERY (fun r->MP_TAC(chacha20_stream_gpr_stable frame r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) [`SP`;`X19`] THEN
    ASM_REWRITE_TAC[]));;

let chacha20_stream_counter_at = new_definition
 `chacha20_stream_counter_at core ctr s <=> read (memory :> bytes32(word_add core (word 48))) s=ctr`;;

let CANDIDATE_CHACHA20_STREAM_RETIRE_COUNTER =
  let run=CANDIDATE_CHACHA20_STREAM_RETIRE_BYTES in let frame=chacha20_run_frame run in
  let ctr=dalek_framed_read frame [] `[(word_add core (word 128):int64,1)]` `memory :> bytes32(p:int64)` `4` in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_counter_at core ctr s /\ action s t ==> chacha20_stream_counter_at core ctr t` in
  let stable=GEN_ALL(prove(mk_imp(`nonoverlapping (word_add core (word 128):int64,1) (word_add core (word 48),4)`,goal),
     REWRITE_TAC[chacha20_stream_counter_at] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
     chacha20_stream_read_slot ctr `word_add core (word 48):int64` `4` THEN ASM_REWRITE_TAC[])) in
  chacha20_apply_stable run stable;;

let chacha20_stream_short_return tail =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_block`))) in
  let block=mk_comb(`chacha20_stream_block_byte`,mk_comb(`chacha20_block`,v)) in
  let n=`len:num` and ctr=`word_add (chacha20_counter v) (word 1)` in
  let nth=UNDISCH(UNDISCH(SPEC n tail)) in
  let concrete=REWRITE_RULE[TRANS stream_tail_apply_mc (SYM aead_stream_apply_mc);WORD_SUB_0]
   (SPECL [`pc:num`;`core:int64`;`dst:int64`;`word 0:int64`;`word len:int64`;`plain:num->byte`;block] nth) in
  let conditions=mk_conj(list_mk_conj(hyp concrete),fst(dest_imp(concl concrete))) in
  let bounds,layout=CONJ_PAIR(ASSUME conditions) in
  let concrete=DISCH conditions (itlist PROVE_HYP (CONJUNCTS bounds) (MP concrete layout)) in
  let mid=INST[ctr,`ctr:int32`] (SPEC_ALL(chacha20_apply_stable concrete (chacha20_stream_tail_context_stable concrete))) in
  let early=INST[`plain:num->byte`,`text:num->byte`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_SHORT_SOURCE)
  and late=INST[n,`cursor:num`;ctr,`ctr:int32`;`\j. word_xor (plain j) (chacha20_stream_block_byte (chacha20_block v) j)`,`text:num->byte`]
               (SPEC_ALL CANDIDATE_CHACHA20_STREAM_RETIRE_COUNTER) in
  let bound=rand(lhand(snd(dest_forall(concl tail)))) in
  let guard=subst[bound,`limit:num`] `pc=0xb44cd4 /\ 0<len /\ len<limit /\ val(chacha20_counter v)<2 EXP 32-1 /\
                                      chacha20_stream_geometry pc sp core dst len` in
  let framed (goal,tac)=TAC_PROOF((["",ASSUME guard],goal),tac) in
  let rules=[ALL;ALLPAIRS;chacha20_stream_geometry] in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC rules THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN SUBGOAL_THEN `len<64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN REPEAT CONJ_TAC THEN
    FIRST[ASM_REWRITE_TAC[] THEN NO_TAC;ASM_ARITH_TAC THEN NO_TAC;
      ASM_SIMP_TAC[CHACHA20_STREAM_MASK63;VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `len<64 ==> len<2 EXP 64`] THEN NO_TAC;NONOVERLAPPING_TAC])) in
  let connect left right =
    let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
    let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),
      MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
       [BETA_TAC THEN REWRITE_TAC[chacha20_stream_tail_context;chacha20_stream_counter_at] THEN GEN_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CHACHA20_STREAM_BLOCK_PREFIX_BYTES THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC guard THEN REWRITE_TAC rules THEN ARITH_TAC;
        ACCEPT_TAC right]) in MATCH_MP ENSURES_TRANS (CONJ left at) in
  let run=connect (connect (ready early)(ready mid))(ready late) in
  let h,args=strip_comb(concl run) in
  let post=`\s. read PC s=lr /\ read SP s=word_add sp (word 96) /\ read (memory :> bytes8(word_add core (word 128))) s=word len /\
         read (memory :> bytes32(word_add core (word 48))) s=word_add (chacha20_counter v) (word 1) /\
         chacha20_stream_bytes dst len (\j. word_xor (plain j) (chacha20_stream_block_byte (chacha20_block v) j)) s` in
  GEN_ALL(DISCH guard(framed(list_mk_comb(h,[hd args;el 1 args;post;el 3 args]),
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 args) THEN CONJ_TAC THENL
      [REWRITE_TAC[chacha20_stream_counter_at] THEN CONV_TAC TAUT;ACCEPT_TAC run])));;

let CANDIDATE_CHACHA20_STREAM_SHORT =
  chacha20_stream_short_return CANDIDATE_CHACHA20_STREAM_TAIL;;
