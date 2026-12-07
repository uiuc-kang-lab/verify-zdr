(* Establish the twenty-one contracts from the two linked field kernels.
   They share an incoming SP. Multiplication uses all 224 scratch bytes;
   squaring uses the top 96 bytes. *)
let dalek_pow_leaf_geometry =
 `aligned 16 (aux:int64) /\
  ALLPAIRS nonoverlapping [(sp,816);(aux,224);(dst,80)]
                          [(word(pc+1104),400);(word(pc+2972),664)]`;;
let dalek_pow_leaf_code =
 `!s. (D:armstate->bool) s ==>
       aligned_bytes_loaded s (word(pc+1104)) candidate_dalek_pow2k_mc /\
       aligned_bytes_loaded s (word(pc+2972)) candidate_dalek_fieldmul_mc`;;
let dalek_lift_field_contract global stable sc guard =
 let frame=rand(concl sc) in
 let inc=prove(vsubst [frame,`L:armstate->armstate->bool`;global,`G:armstate->armstate->bool`]
    `(L:armstate->armstate->bool) subsumed G`,REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC) in
 let lifted=BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ (ASSUME stable) (CONJ inc sc))) in
 let _,parts=strip_comb(concl lifted) in
 MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [el 1 parts;el 2 parts] THEN
 BETA_TAC THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN
   ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
   ASM_MESON_TAC[guard];ALL_TAC] THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
 MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
  [REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC lifted];;

let CANDIDATE_DALEK_POW22501_FIELD_CALLS =
 let guard=list_mk_conj [dalek_power_layout;dalek_pow_leaf_geometry;dalek_pow_leaf_code;dalek_power_domain_stable] in
 let prove_site (offset,dst,src,op as line) =
   let d=dalek_power_address dst and a=dalek_power_address src and b=dalek_power_parameter op in
   let rp=mk_icomb(`word:num->int64`,dalek_power_at(dalek_power_return offset)) in
   let t=dalek_power_at(dalek_power_target op) in
   let leaf=match op with
     | Square n -> SPECL [t;`word_add aux (word 128):int64`;a;d;`u:num`;mk_small_numeral n;rp] CANDIDATE_DALEK_POW2K_REP
     | Multiply _ -> SPECL [t;`aux:int64`;a;b;d;`u:num`;`v:num`;rp] CANDIDATE_DALEK_FIELDMUL_REP in
   let target=dalek_power_leaf line in
   let geometry=REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN
     (FIRST_ASSUM ACCEPT_TAC ORELSE (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
   GEN_ALL(prove(mk_imp(guard,target),
     DISCH_THEN(fun th->let gs=CONJUNCTS th in
       MAP_EVERY (STRIP_ASSUME_TAC o REWRITE_RULE[ALL;ALLPAIRS]) (butlast gs) THEN ASSUME_TAC(last gs)) THEN
     REPEAT GEN_TAC THEN MP_TAC leaf THEN ANTS_TAC THENL [geometry;DISCH_THEN(fun sc ->
       dalek_lift_field_contract dalek_power_frame dalek_power_domain_stable sc (ASSUME dalek_pow_leaf_code))])) in
 map prove_site dalek_power_schedule;;
