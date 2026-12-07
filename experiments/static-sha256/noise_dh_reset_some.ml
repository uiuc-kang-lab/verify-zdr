(* The adapter returns its saved caller's registers and 32 contribution
   bytes after clearing the Snow receiver. *)
let CANDIDATE_DH_ADAPTER_RESET_SOME_RETURN =
  let asp=`word_add ms (word 4992):int64` in
  let reset=SPEC_ALL CANDIDATE_DH_ADAPTER_RESET_FROM_FIXED_BASE in
  let pack=INST[asp,`sp:int64`;`0xb0ea80`,`pc:num`] (SPEC_ALL CANDIDATE_DH_ADAPTER_SOME_SAVED) in
  let rg,re=dest_imp(concl reset) and sg,se=dest_imp(concl pack) in
  let h,a=strip_comb re and _,b=strip_comb se in let s,p=dest_abs(el 2 b) in
  let cleared=vsubst[s,`s:armstate`] `read(memory :> bytes256 obj) s=word 0 /\
              read(memory :> bytes256(word_add obj (word 32))) s=point` in
  let guard=list_mk_conj[rg;sg;`nonoverlapping(out:int64,33)(obj:int64,64)`] in
  let conditions=ASSUME guard in let r,rest=CONJ_PAIR conditions in let q,_=CONJ_PAIR rest in
  let goal=mk_imp(guard,list_mk_comb(h,[hd a;el 2 a;mk_abs(s,mk_conj(p,cleared));el 3 b])) in
  let rules=[ALL;ALLPAIRS;C_ARGUMENTS;noise_dh_lanes;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let leave=prove(goal,DISCH_TAC THEN REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules) THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules(MP pack q))) THEN ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC CANDIDATE_DH_ADAPTER_EXEC "s1" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC) in
  GEN_ALL(DISCH guard (MATCH_MP ENSURES_TRANS (CONJ (MP reset r) (MP leave conditions))));;
