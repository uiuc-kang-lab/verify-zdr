let chacha20_stream_bytes_stable run defs writes p n =
  let frame=chacha20_run_frame run in
  let same=dalek_framed_read frame defs writes `memory :> bytes8(p:int64)` `1` in
  let goal=vsubst[frame,`action:armstate->armstate->bool`;p,`p:int64`;n,`n:num`]
    `!s t. chacha20_stream_bytes p n text s /\ action s t ==> chacha20_stream_bytes p n text t` in
  let guard=dalek_region_layout writes (mk_list([mk_pair(p,n)],type_of(mk_pair(p,n)))) in
  GEN_ALL(prove(mk_imp(guard,goal),REWRITE_TAC[chacha20_stream_bytes;ALL;ALLPAIRS] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    let at=mk_binop `word_add:int64->int64->int64` p `word j:int64` in
    MP_TAC(INST[at,`p:int64`] same) THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
       DISCH_TAC THEN ASM_SIMP_TAC[]]));;

let CANDIDATE_CHACHA20_STREAM_SHORT_SOURCE = chacha20_apply_stable CANDIDATE_CHACHA20_STREAM_SHORT_GENERATE
 (chacha20_stream_bytes_stable CANDIDATE_CHACHA20_STREAM_SHORT_GENERATE [SOME_FLAGS]
   `[(sp:int64,96);(word_sub sp (word 176),176);(word_sub sp (word 16),16);
     (word_add core (word 48),4);(word_add core (word 64),64)]` `dst:int64` `len:num`);;

let CANDIDATE_CHACHA20_STREAM_RETIRE_BYTES = chacha20_apply_stable CANDIDATE_CHACHA20_STREAM_RETIRE
 (chacha20_stream_bytes_stable CANDIDATE_CHACHA20_STREAM_RETIRE [] `[(word_add core (word 128):int64,1)]` `dst:int64` `len:num`);;
