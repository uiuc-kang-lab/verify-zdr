(* The all-zero denominator branch is total on every bounded representation,
   including the Edwards identity. *)
let edwards_montgomery_u = new_definition
 `edwards_montgomery_u y z =
   let p=2 EXP 255-19 in let d=dalek_rfc_sub z y in
   if d=0 then 0 else ((z+y) * inverse_mod p d) MOD p`;;
let EDWARDS_PROJECTION_VALUE = prove
 (`!z y. (!i. i<5 ==> y i<2 EXP 52) ==>
    (dalek_field51_number (\i. z i + y i) *
      dalek_field_power (dalek_field51_number(dalek_field51_diff z y) MOD (2 EXP 255-19)) (2 EXP 255-21))
     MOD (2 EXP 255-19) = edwards_montgomery_u (dalek_field51_number y) (dalek_field51_number z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`z:num->num`;`y:num->num`] (el 1 (CONJUNCTS DALEK_DIFFERENTIAL_RESIDUES))) THEN
  ASM_REWRITE_TAC[dalek_field51_bound;dalek_field51_residue] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DALEK_AFFINE_QUOTIENT;edwards_montgomery_u;LET_DEF;LET_END_DEF;DALEK_FIELD51_SUM] THEN
  REWRITE_TAC[dalek_rfc_sub;MOD_MOD_REFL]);;
let CANDIDATE_EDWARDS_TO_MONTGOMERY_VALUE =
 let th=SPEC_ALL CANDIDATE_EDWARDS_TO_MONTGOMERY in
 let guard,_=dest_imp(concl th) in
 let limb=prove(mk_imp(guard,`!i. i<5 ==> y i<2 EXP 52`),MESON_TAC[]) in
 let result=MP (SPECL[`z:num->num`;`y:num->num`] EDWARDS_PROJECTION_VALUE)(MP limb(ASSUME guard)) in
 GEN_ALL(DISCH guard(REWRITE_RULE[result] (MP th(ASSUME guard))));;
let CANDIDATE_EDWARDS_TO_MONTGOMERY_ABI =
 let th=SPEC_ALL CANDIDATE_EDWARDS_TO_MONTGOMERY_VALUE in let guard,g=dest_imp(concl th) in
 let h,parts=strip_comb g in let [step;pre;post;frame]=parts in
 let saved=["fp",`X29`;"r28",`X28`;"r20",`X20`;"r19",`X19`] in
 let kept p=let s,b=dest_abs p in let reads=map(fun (_,r)->list_mk_icomb "read"[r;s])saved in
   mk_abs(s,list_mk_conj(filter(fun t->not(is_eq t && mem(lhs t)reads))(conjuncts b))) in
 let narrow=`MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [memory :> bytes(sp,288);memory :> bytes((work:int64),1040);memory :> bytes(out,32)]` in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[step;kept pre;kept post;narrow])),
   DISCH_TAC THEN REWRITE_TAC dalek_power_abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
   MAP_EVERY(fun (n,r)->ENSURES_PRESERVED_TAC n r)saved THEN
   MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[pre;post] THEN BETA_TAC THEN
   CONJ_TAC THENL[REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   CONJ_TAC THENL[REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
     [REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC(MP th(ASSUME guard))]));;
(* The Y and Z coordinates of the extended Edwards basepoint bound at
   0xad5010 satisfy Y=4/5 modulo p and Z=1. The mapped basepoint is u=9. *)
let EDWARDS_FIXED_BASE_U = prove
 (`edwards_montgomery_u
     (dalek_field51_value 0x6666666666658 0x4cccccccccccc 0x1999999999999 0x3333333333333 0x6666666666666) 1 = 9`,
  REWRITE_TAC[edwards_montgomery_u;dalek_rfc_sub;dalek_field51_value;LET_DEF;LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV INVERSE_MOD_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;
