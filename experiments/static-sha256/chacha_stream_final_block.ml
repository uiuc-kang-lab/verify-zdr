let chacha20_stream_final_xor tail =
  let n=`len:num` in let nth=UNDISCH(UNDISCH(SPEC n tail)) in
  let concrete=REWRITE_RULE[TRANS stream_tail_apply_mc (SYM aead_stream_apply_mc)]
    (SPECL [`pc:num`;`core:int64`;`dst:int64`;`prefix:int64`;`amount:int64`;`plain:num->byte`;`key:num->byte`] nth) in
  let conditions=mk_conj(list_mk_conj(hyp concrete),fst(dest_imp(concl concrete))) in
  let bounds,layout=CONJ_PAIR(ASSUME conditions) in
  let concrete=DISCH conditions (itlist PROVE_HYP (CONJUNCTS bounds) (MP concrete layout)) in
  let mid=SPEC_ALL(chacha20_apply_stable concrete (chacha20_stream_tail_context_stable concrete))
  and late=INST[n,`cursor:num`;`\j:num. word_xor (plain j) (key j):byte`,`text:num->byte`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_RETIRE_COUNTER) in
  let bound=rand(lhand(snd(dest_forall(concl tail)))) in
  let guard=subst[bound,`limit:num`] `aligned 16 sp /\ 0<len /\ len<limit /\ word_and (amount:int64) (word 63)=word len /\
    nonoverlapping (sp,96) (core,129) /\ nonoverlapping (word pc,908) (core,129) /\
    ALLPAIRS nonoverlapping [(dst:int64,len)] [(word pc,908);(core,129);(sp,96)]` in
  let framed (goal,tac)=TAC_PROOF((["",ASSUME guard],goal),tac) in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN
    FIRST[ASM_REWRITE_TAC[] THEN NO_TAC;NONOVERLAPPING_TAC])) in
  let left=ready mid and right=ready late in
  let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),
     MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
      [BETA_TAC THEN REWRITE_TAC[chacha20_stream_tail_context;chacha20_stream_counter_at] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
       ACCEPT_TAC right]) in
  GEN_ALL(DISCH guard (REWRITE_RULE[chacha20_stream_tail_context;chacha20_stream_counter_at]
                         (MATCH_MP ENSURES_TRANS (CONJ left at))));;

let CANDIDATE_CHACHA20_STREAM_FINAL_XOR=chacha20_stream_final_xor CANDIDATE_CHACHA20_STREAM_TAIL;;

let chacha20_stream_generation_context = new_definition
 `chacha20_stream_generation_context pc sp tail n text lr s <=>
    aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\
    read (memory :> bytes64(word_add sp (word 40))) s=lr /\ chacha20_stream_bytes tail n text s`;;

let CANDIDATE_CHACHA20_STREAM_GENERATION_CONTEXT =
  let run=CANDIDATE_CHACHA20_STREAM_GENERATE_TAIL in let frame=chacha20_run_frame run in
  let writes=`[(word_sub sp (word 16):int64,16);(word_add core (word 64):int64,64);(word_add core (word 48),4)]` in
  let same c n=dalek_framed_read frame [SOME_FLAGS] writes c n in
  let code=same `memory :> bytes(p:int64,span)` `span:num` and slot=same `memory :> bytes64(p:int64)` `8` in
  let text=SPEC_ALL(chacha20_stream_bytes_stable run [SOME_FLAGS] writes `tail:int64` `n:num`) in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_generation_context pc sp tail n text lr s /\ action s t ==> chacha20_stream_generation_context pc sp tail n text lr t` in
  let guard=`chacha20_stream_geometry pc sp core tail n` in
  let stable=GEN_ALL(prove(mk_imp(guard,goal),
    REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS;chacha20_stream_generation_context;CHACHA20_STREAM_WRAPPER_IMAGE] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    chacha20_stream_read_slot code `word pc:int64` `908` THEN chacha20_stream_read_slot slot `word_add sp (word 40):int64` `8` THEN
    ASM_REWRITE_TAC[] THEN MP_TAC text THEN ANTS_TAC THENL
     [REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN(MP_TAC o SPECL [`s:armstate`;`t:armstate`]) THEN ASM_REWRITE_TAC[]])) in
  chacha20_apply_stable run stable;;

let chacha20_stream_finish_block bound finalxor =
  let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_block`))) in
  let key=mk_comb(`chacha20_stream_block_byte`,mk_comb(`chacha20_block`,v)) in
  let mask=`word_and (amount:int64) (word 0x7fffffffffffffc0)` in
  let early=INST[`base:int64`,`dst:int64`;`dst:int64`,`tail:int64`;`len:num`,`n:num`;
       `plain:num->byte`,`text:num->byte`;`amount:int64`,`len:int64`;`word len:int64`,`rest:int64`] (SPEC_ALL CANDIDATE_CHACHA20_STREAM_GENERATION_CONTEXT)
  and late=INST[key,`key:num->byte`;mask,`prefix:int64`;`word_add (chacha20_counter v) (word 1)`,`ctr:int32`] (SPEC_ALL finalxor) in
  let guard=subst[bound,`limit:num`] `pc=0xb44cd4 /\ 0<len /\ len<limit /\ word_and (amount:int64) (word 63)=word len /\
    dst=word_add base (word_and amount (word 0x7fffffffffffffc0)) /\ chacha20_stream_geometry pc sp core dst len` in
  let framed (goal,tac)=TAC_PROOF((["",ASSUME guard],goal),tac) in
  let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[chacha20_stream_geometry;ALL;ALLPAIRS] THEN
     DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
     SUBGOAL_THEN `val(word len:int64)=len` ASSUME_TAC THENL [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
     REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC THEN NO_TAC;NONOVERLAPPING_TAC])) in
  let left=ready early and right=ready late in let h,a=strip_comb(concl left) and _,b=strip_comb(concl right) in
  let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
     [SUBGOAL_THEN `word_sub dst (word_and amount (word 0x7fffffffffffffc0)):int64=base` ASSUME_TAC THENL
       [UNDISCH_TAC guard THEN STRIP_TAC THEN ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int64=x`];ALL_TAC] THEN
      BETA_TAC THEN REWRITE_TAC[chacha20_stream_generation_context] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CHACHA20_STREAM_BLOCK_PREFIX_BYTES THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC guard THEN ARITH_TAC;
      ACCEPT_TAC right]) in
  GEN_ALL(DISCH guard(REWRITE_RULE[chacha20_stream_generation_context] (MATCH_MP ENSURES_TRANS (CONJ left at))));;

let CANDIDATE_CHACHA20_STREAM_FINAL_BLOCK =
 chacha20_stream_finish_block (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL))))) CANDIDATE_CHACHA20_STREAM_FINAL_XOR;;
