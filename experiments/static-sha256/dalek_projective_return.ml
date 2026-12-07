(* Hide live callee-saved values at the inner call. The outer epilogue
   restores its own saved words from the unchanged ladder stack. *)
let CANDIDATE_DALEK_AFFINE_QUOTIENT_CALL =
 let th=SPEC_ALL CANDIDATE_DALEK_AFFINE_QUOTIENT in
 let guard,g=dest_imp(concl th) in let head,parts=strip_comb g in
 let s,p=dest_abs(el 1 parts) and _,q=dest_abs(el 2 parts) in
 let regs=[`X29`;`X21`;`X20`;`X19`] in
 let reads=map (fun r->list_mk_icomb "read" [r;s]) regs in
 let keep t=not(is_eq t && mem(lhs t) reads) in
 let pre=mk_abs(s,list_mk_conj(filter keep (conjuncts p)))
 and post=mk_abs(s,list_mk_conj(filter keep (conjuncts q))) in
 let ghosts=map (fun t-> vsubst [`s0:armstate`,s] (lhs t),rhs t) (filter (not o keep) (conjuncts p)) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[hd parts;pre;post;last parts])),
  DISCH_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
  MP_TAC(SPEC `s0:armstate` (REWRITE_RULE[ensures] (MP (INST ghosts th) (ASSUME guard)))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]));;

let dalek_ladder_final_geometry = list_mk_conj
 [vsubst [`asp:int64`,`sp:int64`;`word_add sp (word 48):int64`,`point:int64`] dalek_affine_native_geometry;
  `word_add asp (word 208):int64 = sp /\ aligned 16 sp /\
   ALLPAIRS nonoverlapping [(asp,208);(work,1040);(out,32)] [(sp,352);(word 0xb461b8,716)]`];;
let dalek_ladder_final_frame =
 `MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [memory :> bytes(asp,208);memory :> bytes((work:int64),1040);memory :> bytes(out,32)]`;;
let CANDIDATE_DALEK_AFFINE_QUOTIENT_OUTER_RETURN =
 let th=INST [`asp:int64`,`sp:int64`;`word_add sp (word 48):int64`,`point:int64`;
              `word(0xb461b8+664):int64`,`lr:int64`] (SPEC_ALL CANDIDATE_DALEK_AFFINE_QUOTIENT_CALL) in
 let result=`if z MOD (2 EXP 255-19)=0 then 0 else (x * inverse_mod (2 EXP 255-19) z) MOD (2 EXP 255-19)` in
 let ret=INST [`0xb461b8`,`pc:num`;result,`result:num`] (SPEC_ALL CANDIDATE_DALEK_LADDER_OUTPUT_RETURN) in
 let _,inner=dest_imp(concl th) and _,outer=dest_imp(concl ret) in
 let head,op=strip_comb outer and _,ip=strip_comb inner in
 let s,p=dest_abs(el 1 ip) and _,q=dest_abs(el 1 op) in
 let reqs=conjuncts q in let pre=mk_abs(s,list_mk_conj(conjuncts p @ (hd reqs :: snd(chop_list 4 reqs)))) in
 let ids=[CONJ(fst CANDIDATE_DALEK_MUL_ENCODE_EXEC) TRUTH;CONJ(fst CANDIDATE_DALEK_AFFINE_EXEC) TRUTH] in
 GEN_ALL(prove(mk_imp(dalek_ladder_final_geometry,list_mk_comb(head,[hd op;pre;el 2 op;dalek_ladder_final_frame])),
   DISCH_THEN(fun h->STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS](CONJUNCT1 h)) THEN STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS](CONJUNCT2 h))) THEN
   REWRITE_TAC dalek_power_abi THEN MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC(el 1 op) THEN
   CONJ_TAC THENL [MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN CONJ_TAC THENL
    [MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ALLPAIRS];ALL_TAC] THEN REWRITE_TAC dalek_power_abi THEN
     ARM_ENSURES_SUBSUBLEMMA_TAC ids "s0" "s1" THEN ASM_REWRITE_TAC[];
     MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(el 3 op) THEN CONJ_TAC THENL
      [SUBSUMED_MAYCHANGE_TAC;MATCH_MP_TAC ret THEN ASM_REWRITE_TAC[]]]));;

let CANDIDATE_DALEK_LADDER_PROJECTIVE_RETURN =
 let th=SPEC_ALL CANDIDATE_DALEK_AFFINE_QUOTIENT_OUTER_RETURN in
 let guard,g=dest_imp(concl th) in let head,parts=strip_comb g in let s,p=dest_abs(el 1 parts) in
 let call=INST [`0xb461b8`,`pc:num`] (SPEC_ALL CANDIDATE_DALEK_LADDER_CALLS_AFFINE) in
 let _,props=strip_comb(snd(dest_imp(concl call))) in let _,q=dest_abs(el 1 props) in
 let regs=map (fun r->list_mk_icomb "read" [r;s]) [`PC`;`SP`;`X0`;`X8`;`X30`] in
 let extra=filter (fun t->not(is_eq t && mem(lhs t) regs)) (conjuncts p) in
 let pre=mk_abs(s,list_mk_conj(union (conjuncts q) extra)) in
 let ids=map (fun mc -> CONJ (CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` mc)) TRUTH)
   [candidate_dalek_mul_mc;candidate_dalek_pow22501_mc;candidate_dalek_pow2k_mc;candidate_dalek_fieldmul_mc;candidate_dalek_affine_mc] in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[hd parts;pre;el 2 parts;el 3 parts])),
   DISCH_THEN(fun h->ASSUME_TAC h THEN STRIP_ASSUME_TAC(CONJUNCT2 h)) THEN
   MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC(el 1 parts) THEN CONJ_TAC THENL
    [REWRITE_TAC dalek_power_abi THEN MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN CONJ_TAC THENL
    [MP_TAC call THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC(dalek_inversion_code::dalek_field51_rep::dalek_field51_read::dalek_power_abi) THEN
     ARM_ENSURES_SUBSUBLEMMA_TAC ids "s0" "s1" THEN ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH];
     MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]]));;

(* The 1040-byte nested scratch ends at the affine frame. Its 208 bytes
   end at the ladder frame. The output at 0x300000 sits outside the stack.
   All three write regions are disjoint from the five linked code images. *)
let CANDIDATE_DALEK_LADDER_PROJECTIVE_LAYOUT_WITNESS =
 let locations=[`word 0x100000:int64`,`work:int64`;`word 0x100410:int64`,`asp:int64`;
                `word 0x1004e0:int64`,`sp:int64`;`word 0x300000:int64`,`out:int64`] in
 prove(vsubst locations dalek_ladder_final_geometry,
    REWRITE_TAC[ALL;ALLPAIRS;GSYM WORD_ADD;aligned;VAL_WORD;DIMINDEX_64;DIVIDES_MOD;nonoverlapping] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN CONV_TAC NUM_REDUCE_CONV);;
