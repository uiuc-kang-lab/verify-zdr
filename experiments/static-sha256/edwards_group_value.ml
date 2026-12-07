let edwards_completed_at = new_definition
 `edwards_completed_at out (a,b,c,d) s <=>
    dalek_field51_at out a s /\ dalek_field51_at (word_add out (word 40)) b s /\
    dalek_field51_at (word_add out (word 80)) c s /\ dalek_field51_at (word_add out (word 120)) d s`;;
let edwards_completed_value native vs result definition range_theorem value_theorem =
 let theorem=SPEC_ALL native in
 let guard,body=dest_imp(concl theorem) in let step,args=strip_comb body in
 let s,old=dest_abs(el 2 args) in
 let keep=filter(fun t->not(fst(strip_comb t)=`dalek_field51_at`))(conjuncts old) in
 let bounds=last(CONJUNCTS(ASSUME guard)) in
 let range=MP(SPECL vs range_theorem)bounds in
 let value=MP(SPECL vs value_theorem)bounds in
 let post=mk_abs(s,list_mk_conj(keep @ [list_mk_comb(`edwards_completed_at`,[`out:int64`;result;s]);concl range;concl value])) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(step,[hd args;el 1 args;post;el 3 args])),
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC (el 2 args) THEN CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[range;value;edwards_completed_at;definition;LET_DEF;LET_END_DEF];
    MATCH_MP_TAC theorem THEN ASM_REWRITE_TAC[]]));;

(* Every callee-saved register is restored by the actual epilogue. Remove
   the arbitrary saved values from caller-facing entry and return predicates. *)
let edwards_group_abi native frame =
 let th=SPEC_ALL native in let guard,g=dest_imp(concl th) in
 let h,parts=strip_comb g in let [step;pre;post;wide]=parts in
 let saved=map (fun n->(if n=29 then "fp" else "r"^string_of_int n),mk_const("X"^string_of_int n,[])) (19--29) in
 let kept p=let s,b=dest_abs p in let regs=map (fun(_,r)->list_mk_icomb "read"[r;s]) saved in
   mk_abs(s,list_mk_conj(filter(fun t->not(is_eq t && mem(lhs t) regs))(conjuncts b))) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[step;kept pre;kept post;frame])),
  DISCH_TAC THEN REWRITE_TAC dalek_power_abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY(fun(n,r)->ENSURES_PRESERVED_TAC n r)saved THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[pre;post] THEN BETA_TAC THEN
  CONJ_TAC THENL[REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL[REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC wide THEN CONJ_TAC THENL
   [REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC(MP th(ASSUME guard))]));;
