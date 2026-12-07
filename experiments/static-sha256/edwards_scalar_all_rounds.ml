(* All 64 signed windows execute between offsets 740 and 1468. The saved
   caller registers and output pointer survive every inner operation. *)
let CANDIDATE_EDWARDS_SCALAR_ALL_ROUNDS =
 let digits=`edwards_scalar_digit_array raw` and g=`edwards_scalar_loop_layout sp deep /\ edwards_table_extended_ok point /\ val(raw:int256)<2 EXP 255` in
 let ctx=ASSUME g and f=edwards_scalar_saved_frame in
 let ini=MP(SPEC_ALL CANDIDATE_EDWARDS_SCALAR_FIRST_SEEDED)ctx
 and setup=INST[digits,`digits:num->byte`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_LOOP_ENTER) in
 let range=MATCH_MP EDWARDS_SCALAR_DIGIT_ARRAY_RANGE(CONJUNCT2(CONJUNCT2 ctx)) in
 let loop=MP(INST[digits,`digits:num->byte`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_LOWER_63))
    (CONJ(CONJUNCT1 ctx)(CONJ(CONJUNCT1(CONJUNCT2 ctx))range)) in
 let lift t=let h,r=strip_comb(concl t) in MP(prove(mk_imp(g,list_mk_comb(h,[hd r;el 1 r;el 2 r;f])),DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(el 3 r) THEN CONJ_TAC THENL
     [REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC t]))ctx in
 let id=prove(vsubst[f,`fr:armstate->armstate->bool`]`(fr:armstate->armstate->bool) ,, fr=fr`,REWRITE_TAC dalek_power_abi THEN MAYCHANGE_IDEMPOT_TAC) in
 let total=end_itlist(fun a b->MATCH_MP ENSURES_TRANS_SIMPLE(CONJ id(CONJ a b)))(map lift [ini;setup;loop]) in
 let saved=MP(SPEC_ALL EDWARDS_SCALAR_RETURN_DATA_STABLE)(CONJUNCT1 ctx) in
 GEN_ALL(DISCH g(BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ saved total))));;
