(* Fixed ELF geometry for the nested calls in as_affine. work+1040
   is the incoming stack pointer of each child. *)
let dalek_affine_native_geometry = list_mk_conj
 [vsubst [`0xb455f0`,`pc:num`] dalek_affine_value_layout;
  `aligned 16 (work:int64)`;
  vsubst [dalek_inversion_regions,`images:(int64#num)list`]
   `ALLPAIRS nonoverlapping [(sp:int64,208);(work,1040);(out,32)] images`];;
let CANDIDATE_DALEK_AFFINE_FIELD =
 let d=`dalek_inversion_code` and pc=`0xb455f0` in
 let fix=[d,`D:armstate->bool`;pc,`pc:num`] in
 let outer=INST fix (SPEC_ALL CANDIDATE_DALEK_AFFINE_INVERSION_SUBROUTINE) in
 let guard,body=dest_imp(concl outer) in
 let _,rest=dest_conj guard in let stable,_=dest_conj rest in
 let global=dalek_affine_value_frame in
 let normalize=REWRITE_TAC[ALL;ALLPAIRS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] in
 let geometry=normalize THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
 let fields=prove(`!s. dalek_inversion_code s ==>
     aligned_bytes_loaded s (word 0xb457d4) candidate_dalek_pow2k_mc /\
     aligned_bytes_loaded s (word 0xb45f20) candidate_dalek_fieldmul_mc`,
     SIMP_TAC[dalek_inversion_code]) in
 let powsp=`word_add work (word 224):int64` in
 let powersubst=[d,`D:armstate->bool`;`0xb45384`,`pc:num`;powsp,`sp:int64`;`work:int64`,`aux:int64`;
    dalek_affine_stack 40,`dst:int64`;`word_add point (word 40):int64`,`src:int64`;
    `word(0xb455f0+44):int64`,`lr:int64`;`u:num`,`z:num`] in
 let nativepow=INST powersubst (SPEC_ALL CANDIDATE_DALEK_POW22501_NATIVE) in
 let powercode=INST powersubst (SPEC_ALL CANDIDATE_DALEK_POWER_CODE_STABLE) in
 let return args=let _,r,_,_,_,_=args in mk_icomb(`word:num->int64`,mk_binop `(+):num->num->num` pc (mk_small_numeral r)) in
 let derive line =
   let offset,_,target,dst,a,b=line in
   let t=mk_small_numeral target and lr=return line in
   let contract=vsubst fix (dalek_affine_leaf line) in
   let source=if offset=0 then nativepow else if offset=44 then
     SPECL[t;`word_add work (word 944):int64`;a;dst;`u:num`;`5`;lr] CANDIDATE_DALEK_POW2K_REP
    else SPECL[t;`word_add work (word 816):int64`;a;b;dst;`u:num`;`v:num`;lr] CANDIDATE_DALEK_FIELDMUL_REP in
   prove(mk_imp(dalek_affine_native_geometry,contract),
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ALL;ALLPAIRS]) THEN REPEAT GEN_TAC THEN
    SUBGOAL_THEN stable ASSUME_TAC THENL
     [MATCH_MP_TAC (SPEC_ALL CANDIDATE_DALEK_AFFINE_CODE_STABLE) THEN geometry;ALL_TAC] THEN
    MP_TAC source THEN ANTS_TAC THENL
     [if offset<>0 then geometry else
        REPEAT CONJ_TAC THEN W(fun (_,w) ->
          if not(is_forall w) then geometry
          else if is_forall(snd(dest_forall w)) then MATCH_MP_TAC powercode THEN geometry
          else REWRITE_TAC[dalek_inversion_code;ARITH] THEN MESON_TAC[]);
      DISCH_THEN(fun sc-> if offset<>0 then dalek_lift_field_contract global stable sc fields else
        let _,parts=strip_comb(concl sc) in
        MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [el 1 parts;el 2 parts] THEN
        BETA_TAC THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN
          ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN ASM_MESON_TAC[dalek_inversion_code];ALL_TAC] THEN
        CONJ_TAC THENL [REPEAT STRIP_TAC THEN
          RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH]) THEN
          ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH];ALL_TAC] THEN
        MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC (el 3 parts) THEN CONJ_TAC THENL
         [REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC sc])]) in
 let obligations=map derive dalek_affine_schedule in
 GEN_ALL(prove(mk_imp(dalek_affine_native_geometry,body),
   DISCH_THEN(fun h -> let hs=CONJUNCTS h in
      ACCEPT_TAC(MP outer (CONJ (CONJUNCT1 h)
        (CONJ (MP (SPEC_ALL CANDIDATE_DALEK_AFFINE_CODE_STABLE) (last hs))
              (end_itlist CONJ (map (fun th->MP th h) obligations))))))));;

let CANDIDATE_DALEK_AFFINE_QUOTIENT =
 REWRITE_RULE[DALEK_AFFINE_QUOTIENT] CANDIDATE_DALEK_AFFINE_FIELD;;
