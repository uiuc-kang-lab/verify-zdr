(* The cache prefix writes its destination bytes and local stack frame.
   The remaining plaintext, cipher state and three executable images survive. *)
let chacha20_cached_rest = new_definition
 `chacha20_cached_rest pc core buf q r v msg plain s <=>
    chacha20_stream_source pc core buf q v msg s /\ chacha20_stream_block_code s /\
    chacha20_stream_bytes (chacha20_bulk_address buf q) r plain s`;;

let CANDIDATE_CHACHA20_CACHED_REST_STABLE =
 let run=CANDIDATE_CHACHA20_STREAM_EXHAUST_CACHE in
 let frame=chacha20_run_frame run and writes=`[(sp:int64,96);(dst:int64,k:num)]` in
 let same=dalek_framed_read frame [SOME_FLAGS] writes `memory :> bytes(p:int64,span)` `span:num` in
 let keep=SPEC_ALL(chacha20_bulk_stable_words frame [SOME_FLAGS] writes) in
 let bytes=INST[`chacha20_bulk_address buf q`,`bufaddr:int64`;`r:num`,`nr:num`] (SPEC_ALL(chacha20_stream_bytes_stable run [SOME_FLAGS] writes `bufaddr:int64` `nr:num`)) in
 let goal=vsubst[frame,`action:armstate->armstate->bool`]
    `!s t. chacha20_cached_rest pc core buf q r v msg plain s /\ action s t ==> chacha20_cached_rest pc core buf q r v msg plain t` in
 let guard=dalek_region_layout writes `[(word pc:int64,908);(word 0xb44358,872);(word 0xb44118,576);(core,64);(buf,64*q+r)]` in
 GEN_ALL(prove(mk_imp(guard,goal),REWRITE_TAC[chacha20_cached_rest;chacha20_stream_source;chacha20_stream_block_code;
    CHACHA20_STREAM_WRAPPER_IMAGE;CHACHA20_STREAM_BULK_IMAGE;SNOW_STREAM_BLOCK_IMAGE;ALLPAIRS;ALL] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    chacha20_stream_read_slot same `word pc:int64` `908` THEN chacha20_stream_read_slot same `word 0xb44358:int64` `872` THEN
    chacha20_stream_read_slot same `word 0xb44118:int64` `576` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    [MP_TAC(INST[`core:int64`,`base:int64`] keep) THEN ANTS_TAC THENL
      [REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
     X_GEN_TAC `j:num` THEN DISCH_TAC THEN MP_TAC(INST[`chacha20_bulk_address buf j`,`base:int64`] keep) THEN ANTS_TAC THENL
      [REWRITE_TAC[ALL;ALLPAIRS;chacha20_bulk_address] THEN NONOVERLAPPING_TAC;DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
     MP_TAC(INST[`plain:num->byte`,`text:num->byte`] bytes) THEN ANTS_TAC THENL
      [REWRITE_TAC[ALL;ALLPAIRS;chacha20_bulk_address] THEN NONOVERLAPPING_TAC;
       DISCH_THEN(MP_TAC o SPECL [`s:armstate`;`t:armstate`]) THEN ASM_REWRITE_TAC[]]]));;
(* Continue the exhausted-cache path through the remaining ChaCha20 blocks and
   the linked return. The first k destination bytes survive the remaining calls. *)
let chacha20_cached_resume limit resume =
 let v=mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
 let fixed=`0xb44cd4` and tail=`word_add dst (word k):int64` in
 let stable=INST[`residual:num->byte`,`plain:num->byte`] (SPEC_ALL CANDIDATE_CHACHA20_CACHED_REST_STABLE) in
 let prefix=chacha20_apply_stable CANDIDATE_CHACHA20_STREAM_EXHAUST_CACHE stable in
 let pre=INST[fixed,`pc:num`;`k+m`,`n:num`;tail,`buf:int64`;`m DIV 64`,`q:num`;`m MOD 64`,`r:num`;
               mk_comb(`chacha20_counter`,v),`ctr:int32`] (SPEC_ALL prefix) in
 let writes=`[(sp:int64,96);(word_sub sp (word 176),176);(word_sub sp (word 16),16);
      (word_add core (word 48),4);(word_add core (word 64),64);(word_add core (word 128),1);
      (dst:int64,64*(n DIV 64));(chacha20_bulk_address dst (n DIV 64),n MOD 64)]` in
 let frame=chacha20_run_frame resume in
 let aliases=[`out:int64`,`chacha20_bulk_address dst (n DIV 64)`;`q:num`,`n DIV 64`;`r:num`,`n MOD 64`] in
 let same=INST(map(fun (a,b)->b,a) aliases)
    (dalek_framed_read (subst aliases frame) [SOME_FLAGS] (subst aliases writes) `memory :> bytes(p:int64,span)` `span:num`) in
 let same=INST[`prefix:int64`,`p:int64`;`k:num`,`span:num`] same in
 let layout=dalek_region_layout writes `[(prefix:int64,k:num)]` in
 let goal=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_bytes prefix k text s /\ action s t ==> chacha20_stream_bytes prefix k text t` in
 let saved=GEN_ALL(prove(mk_imp(mk_conj(`k<64`,layout),goal),STRIP_TAC THEN ASM_SIMP_TAC[CHACHA20_CACHED_BYTE_IMAGE] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC same THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[])) in
 let after=chacha20_apply_stable resume saved in
 let processed=`\(j:num). word_xor (plain j) (key j):byte` in
 let after=INST[tail,`dst:int64`;`dst:int64`,`prefix:int64`;`m:num`,`n:num`;`residual:num->byte`,`plain:num->byte`;
               processed,`text:num->byte`] (SPEC_ALL after) in
 let guard=subst[limit,`limit:num`] `0<k /\ k<64 /\ val(c:byte)+k=64 /\ k+m<2 EXP 63 /\ m MOD 64<limit /\
   (m+63) DIV 64<=2 EXP 32-1-val(chacha20_counter v) /\ chacha20_stream_geometry 0xb44cd4 sp core dst (k+m)` in
 let rules=[chacha20_stream_geometry;ALL;ALLPAIRS;chacha20_bulk_address;CHACHA20_STREAM_DECOMPOSE;
            ARITH_RULE `(k+m)-k=m`;WORD_ADD_ASSOC;GSYM WORD_ADD] in
 let framed(g,tac)=TAC_PROOF((["",ASSUME guard],g),tac) in
 let ready th=MP th (framed(fst(dest_imp(concl th)),FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC rules THEN
     DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN MP_TAC(SPEC `m:num` CHACHA20_STREAM_DECOMPOSE) THEN
     STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_ARITH_TAC THEN NO_TAC;NONOVERLAPPING_TAC])) in
 let pre=REWRITE_RULE[ARITH_RULE `(k+m)-k=m`;TRANS stream_tail_apply_mc (SYM aead_stream_apply_mc)] (ready pre) and after=ready after in
 let h,a=strip_comb(concl pre) and _,b=strip_comb(concl after) in
 let at=framed(list_mk_comb(h,[hd a;el 2 a;el 2 b;el 3 b]),MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 b) THEN CONJ_TAC THENL
  [BETA_TAC THEN REWRITE_TAC[chacha20_cached_rest;chacha20_stream_source;chacha20_stream_block_code] THEN
   GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ACCEPT_TAC after]) in
 GEN_ALL(DISCH guard (REWRITE_RULE[chacha20_cached_rest;chacha20_stream_source;chacha20_stream_block_code]
      (MATCH_MP ENSURES_TRANS (CONJ pre at))));;

(* Both arbitrary memory images in the prefix cut can be chosen from each
   initial state. They disappear from the method's public calling convention. *)
let chacha20_cached_caller run =
 let src=SPEC_ALL run in let guard,judgment=dest_imp(concl src) in
 let h,a=strip_comb judgment in let s,pred=dest_abs(el 1 a) in
 let state=`state:num` and rest=`rest:num` in
 let parts=filter(fun tm->not(vfree_in state tm || vfree_in rest tm)) (conjuncts pred) in
 let pre=mk_abs(s,list_mk_conj parts) in
 let result=list_mk_comb(h,[hd a;pre;el 2 a;el 3 a]) in
 let actual=GENL[state;rest] (REWRITE_RULE[ensures] (MP src (ASSUME guard))) in
 let core=`read (memory :> bytes(core,64)) s` and buf=`read (memory :> bytes(word_add dst (word k),m)) s` in
 let ready=GEN_ALL(prove(mk_imp(guard,result),DISCH_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC s THEN STRIP_TAC THEN
     MP_TAC(SPECL [core;buf;s] actual) THEN ASM_REWRITE_TAC[])) in
 REWRITE_RULE[CONJUNCT2(SPEC `m:num` CHACHA20_STREAM_DECOMPOSE)] ready;;

let CANDIDATE_CHACHA20_STREAM_CROSS_CACHE = chacha20_cached_caller
 (chacha20_cached_resume (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL))))) CANDIDATE_CHACHA20_STREAM_RESUME);;

let CANDIDATE_CHACHA20_STREAM_CROSS_CACHE_STATE = chacha20_cached_caller
 (chacha20_cached_resume (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL))))) CANDIDATE_CHACHA20_STREAM_RESUME_STATE);;
