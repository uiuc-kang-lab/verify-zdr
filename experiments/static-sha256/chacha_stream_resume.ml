let CANDIDATE_CHACHA20_STREAM_DISPATCH_ZERO_COUNTER =
  let run=CANDIDATE_CHACHA20_STREAM_DISPATCH_ZERO in let frame=chacha20_run_frame run in
  let writes=`[(word_add sp (word 8):int64,24);(word_sub sp (word 176),176);(word_add core (word 128),1)]` in
  let ctr=dalek_framed_read frame [] writes `memory :> bytes32(p:int64)` `4` in
  let goal=vsubst[frame,`action:armstate->armstate->bool`]
   `!s t. chacha20_stream_counter_at core ctr s /\ action s t ==> chacha20_stream_counter_at core ctr t` in
  let stable=GEN_ALL(prove(mk_imp(`chacha20_stream_geometry pc sp core dst 0`,goal),REWRITE_TAC[ALL;ALLPAIRS;chacha20_stream_geometry;chacha20_stream_counter_at] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    chacha20_stream_read_slot ctr `word_add core (word 48):int64` `4` THEN ASM_REWRITE_TAC[])) in
  chacha20_apply_stable run stable;;

let CANDIDATE_CHACHA20_STREAM_RESUME = chacha20_stream_length_return
 (chacha20_stream_cases (rand(lhand(snd(dest_forall(concl CANDIDATE_CHACHA20_STREAM_TAIL))))) true
    CANDIDATE_CHACHA20_STREAM_DISPATCH_ZERO_COUNTER CANDIDATE_CHACHA20_STREAM_DISPATCH_ALIGNED
    CANDIDATE_CHACHA20_STREAM_DISPATCH_SHORT_RETURN CANDIDATE_CHACHA20_STREAM_DISPATCH_MIXED);;
