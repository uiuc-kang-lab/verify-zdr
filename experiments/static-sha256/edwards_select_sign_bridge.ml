(* At the loop exit, one more indirect choice call leaves the 20 selected
   limbs untouched. Its 16-byte frame lies just below the 224-byte selector
   frame, including the original caller's saved registers. *)
let CANDIDATE_EDWARDS_SELECT_SIGN_CHOICE =
 let s=`s:armstate` and slots=edwards_save_slots edwards_select_slots in
 let common=[`read SP s=sp /\ read X19 s=out /\ read X29 s=word_add sp (word 128)`;
       edwards_select_acc `sp:int64` `a:num->int64`;slots] in
 let image=`aligned_bytes_loaded s (word pc) candidate_edwards_select_mc`
 and black=`aligned_bytes_loaded s (word 0xb46528) candidate_dalek_black_box_mc` in
 let pre=mk_abs(s,list_mk_conj([image;`read PC s=word(pc+332)`;black;`read X24 s=word_zx(edwards_select_signed neg mag)`] @ common))
 and mid=mk_abs(s,list_mk_conj([black;`read X0 s=word(bitval neg) /\ read X30 s=word(pc+340)`] @ common))
 and post=mk_abs(s,list_mk_conj([image;`read PC s=word(pc+340)`;`read X0 s=word(bitval neg)`] @ common)) in
 let helper=SPECL[`0xb46528`;`bb:int64`;`word(pc+340):int64`;`word(bitval neg):byte`] CANDIDATE_DALEK_CHOICE_ID in
 let stable=SPEC_ALL EDWARDS_SCAN_CODE_STABLE in let geo,inv=dest_imp(concl stable) in
 let use keep th=MP_TAC th THEN ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_ARITH_TAC;NONOVERLAPPING_TAC];
   DISCH_THEN(fun leaf->let kept=if not keep then leaf else
     let frame=rand(concl leaf) in let contained=prove
      (vsubst[frame,`L:armstate->armstate->bool`;edwards_select_step_frame,`G:armstate->armstate->bool`]
       `(L:armstate->armstate->bool) subsumed G`,REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC) in
     BETA_RULE(MATCH_MP DALEK_FIELD_DOMAIN_RULE(CONJ(ASSUME inv)(CONJ contained leaf))) in
     MP_TAC(REWRITE_RULE[edwards_select_choice_code]kept)) THEN
   ARM_ENSURES_SUBSUBLEMMA_TAC[CONJ(fst CANDIDATE_EDWARDS_SELECT_EXEC) TRUTH] "s0" "s1" THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `neg:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV] in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `edwards_select_layout pc sp bb table /\ mag<9 /\ (neg ==> 0<mag) ==>
   ensures arm P Q (MAYCHANGE[PC;SP;X0;X30] ,, MAYCHANGE[memory :> bytes(bb,16)] ,, MAYCHANGE[events])`,
  REWRITE_TAC[edwards_select_layout;ALL;ALLPAIRS] THEN STRIP_TAC THEN
  SUBGOAL_THEN inv ASSUME_TAC THENL [MATCH_MP_TAC stable THEN REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `0xb46528` mid THEN CONJ_TAC THENL
   [use true (SPEC_ALL CANDIDATE_EDWARDS_SELECT_SIGN_CALL);use false helper]));;
