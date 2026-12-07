(* Preserve projection code and the four outer spill slots across the entire
   scalar, keeping the source/output values supplied by the fixed wrapper. *)
let CANDIDATE_FIXED_BASE_EXTENDED_KEPT =
 let carry ctx pass entered raw =
  let at n=edwards_select_offset `bottom:int64` n and f=edwards_fixed_inner_frame in
  let start=INST[at 4480,`sp:int64`](SPEC_ALL EDWARDS_FIXED_WRAPPER_PROJECTION_CODE) in
  let entered=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ(MP start(pass(fst(dest_imp(concl start)))))entered)) in
  let h,r=strip_comb(concl raw) and g=concl ctx in
  let lift=MP(prove(mk_imp(g,list_mk_comb(h,[hd r;el 1 r;el 2 r;f])),DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(el 3 r) THEN CONJ_TAC THENL
      [REWRITE_TAC(WORD_ADD_ASSOC_CONSTS::ARITH::SOME_FLAGS::dalek_power_abi) THEN SUBSUMED_MAYCHANGE_TAC;
       ACCEPT_TAC raw]))ctx in
  let stable=MP(SPEC_ALL EDWARDS_FIXED_SCALAR_PROJECTION_KEPT)(CONJUNCT1(CONJUNCT1 ctx)) in
  entered,BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable lift)),[edwards_fixed_projection_kept] in
 edwards_fixed_extended carry;;
