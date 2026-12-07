(* The real pair-returning function with its internal kernel premises discharged. *)
let CANDIDATE_DALEK_POW22501_NATIVE_RESTORES =
 let th=SPEC_ALL CANDIDATE_DALEK_POW22501_SUBROUTINE in
 let guard,goal=dest_imp(concl th) in
 let layout,rest=dest_conj guard in let stable,_=dest_conj rest in
 let needs=list_mk_conj [layout;dalek_pow_leaf_geometry;dalek_pow_leaf_code;stable] in
 let leaves=map (fun t-> MP (SPEC_ALL t) (ASSUME needs)) CANDIDATE_DALEK_POW22501_FIELD_CALLS in
 GEN_ALL(prove(mk_imp(needs,goal),DISCH_THEN(fun h->
    let l,r=CONJ_PAIR h in
    ACCEPT_TAC(MP th (CONJ l (CONJ (CONJUNCT2(CONJUNCT2 r)) (end_itlist CONJ leaves)))))));;

let DALEK_FIELD51_POWER_ONE = prove
 (`!a v s. dalek_field51_rep a v s ==> dalek_field51_rep a (dalek_field_power v 1) s`,
  REWRITE_TAC[dalek_field51_rep;dalek_field51_read;dalek_field_power;EXP_1] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MOD_MOD_REFL]);;

let CANDIDATE_DALEK_POW22501_NATIVE =
 let th=SPEC_ALL CANDIDATE_DALEK_POW22501_NATIVE_RESTORES in
 let guard,g=dest_imp(concl th) in let head,parts=strip_comb g in
 let [step;pre;post;frame]=parts in
 let saved=["fp",`X29`;"r28",`X28`;"r20",`X20`;"r19",`X19`] in
 let hide p=let s,b=dest_abs p in let reads=map(fun (_,r)->list_mk_icomb "read" [r;s]) saved in
   mk_abs(s,list_mk_conj(filter (fun t->not(is_eq t && mem (lhs t) reads)) (conjuncts b))) in
 let narrow=`MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [memory :> bytes(sp,816);memory :> bytes((aux:int64),224);memory :> bytes(dst,80)]` in
 let unscaled=subst [`z:num`,`dalek_field_power z 1`] (hide pre) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[step;unscaled;hide post;narrow])),
   DISCH_TAC THEN REWRITE_TAC dalek_power_abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
   MAP_EVERY(fun (name,r)->ENSURES_PRESERVED_TAC name r) saved THEN
   MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN BETA_TAC THEN
   CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DALEK_FIELD51_POWER_ONE];ALL_TAC] THEN
   CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
    [REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC(MP th (ASSUME guard))]));;
