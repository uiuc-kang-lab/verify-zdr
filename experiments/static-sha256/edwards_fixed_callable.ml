(* Retain only the caller-visible output and ABI, while the native proof
   still covers all scalar, projection, and epilogue instructions. *)
let CANDIDATE_FIXED_BASE_CALLABLE =
 let th=REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;ARITH](SPEC_ALL CANDIDATE_FIXED_BASE_COMPLETE_SAVED) in
 let guard,en=dest_imp(concl th) in let h,[step;pre;post;frame]=strip_comb en in
 let aux=["fp",`X29`;"r28",`X28`;"r23",`X23`;"r22",`X22`;"r21",`X21`;"r20",`X20`;"r19",`X19`] in
 let s,b=dest_abs pre in let data=filter(fun t->not(is_eq t && exists(fun(_,r)->aconv(lhs t)(list_mk_icomb "read"[r;s]))aux))(conjuncts b) in
 let result=`edwards_montgomery_u (dalek_field51_number(FST(SND(edwards_fixed_result_fields raw))))
      (dalek_field51_number(FST(SND(SND(edwards_fixed_result_fields raw)))))` in
 let value=mk_eq(`read(memory :> bytes256 out) s`,mk_icomb(`word:num->int256`,result)) in
 let keep=mk_abs(s,mk_conj(`read PC s = lr`,value)) in
 let f=`MAYCHANGE[X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE[memory :> bytes(bottom,4864);memory :> bytes(seed,32);memory :> bytes(out,32)]` in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[step;mk_abs(s,list_mk_conj data);keep;f])),
   DISCH_TAC THEN REWRITE_TAC dalek_power_abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
   MAP_EVERY(fun(n,r)->ENSURES_PRESERVED_TAC n r)aux THEN
   MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[pre;post] THEN BETA_TAC THEN
   CONJ_TAC THENL[REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   CONJ_TAC THENL[REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
    [REWRITE_TAC(dalek_power_abi@[SOME_FLAGS;WORD_ADD_ASSOC_CONSTS;ARITH]) THEN SUBSUMED_MAYCHANGE_TAC;
     ACCEPT_TAC(MP th(ASSUME guard))]));;
