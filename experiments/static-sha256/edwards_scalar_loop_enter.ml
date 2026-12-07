(* The two instructions following the initial completed sum set X22 = 62
   and X23 = SP+1280. No memory or point register is changed at this edge. *)
let EDWARDS_SCALAR_RESIDENT_LOOP = prove
 (`!sp point digits s. edwards_scalar_loop_data sp point digits s <=>
    edwards_scalar_resident_data sp point digits s /\ read X20 s=word_add sp (word 1632) /\
     read X21 s=word_add sp (word 1792) /\ read X23 s=word_add sp (word 1280)`,
  REWRITE_TAC[edwards_scalar_loop_data;edwards_scalar_resident_data] THEN REPEAT GEN_TAC THEN CONV_TAC TAUT);;
let EDWARDS_SCALAR_RESIDENT_MEMORY = prove
 (`!sp point digits s t. read memory t=read memory s /\ read SP t=read SP s /\ read X29 t=read X29 s /\
   edwards_scalar_resident_data sp point digits s ==> edwards_scalar_resident_data sp point digits t`,
  REWRITE_TAC[edwards_scalar_resident_data;edwards_scalar_lookup_data;edwards_scalar_product_code;edwards_select_data;
    edwards_select_choice_code;edwards_double_leaf_code;edwards_add_leaf_code;edwards_select_table;edwards_select_table_row;
    DALEK_CODE_AS_MEMORY;READ_COMPONENT_COMPOSE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;
let CANDIDATE_EDWARDS_SCALAR_LOOP_ENTER =
 let start=INST[`0xb47268`,`pc:num`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_LOOP_START) in let h,r=strip_comb(concl start) in let f=el 3 r in
 let d=`\s. edwards_scalar_resident_data sp point digits s /\ read X20 s=word_add sp (word 1632) /\ read X21 s=word_add sp (word 1792) /\
   edwards_completed_at (word_add sp (word 1632)) (edwards_scalar_rounds point digits 0) s` in
 let keep=prove(vsubst[f,`fr:armstate->armstate->bool`;d,`D:armstate->bool`]
   `!s t:armstate. D s /\ fr s t ==> D t`,MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN
    BETA_TAC THEN DISCH_THEN(fun both-> let data,r=CONJ_PAIR both in let facts=CONJUNCTS data in
     let memory=MP(edwards_no_memory f)r and reg z=MP(edwards_copy_read_reg f [] z)r in
     let resident=MATCH_MP EDWARDS_SCALAR_RESIDENT_MEMORY(end_itlist CONJ[memory;reg `SP`;reg `X29`;hd facts]) in
     ACCEPT_TAC(end_itlist CONJ[resident;TRANS(reg `X20`)(el 1 facts);TRANS(reg `X21`)(el 2 facts);
       MATCH_MP EDWARDS_SCALAR_COMPLETED_MEMORY(CONJ memory(el 3 facts))]))) in
 let framed=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ keep start)) in let _,z=strip_comb(concl framed) in
 GEN_ALL(prove(list_mk_comb(h,[hd z;`edwards_scalar_start_state sp point digits`;`edwards_scalar_loop_state sp point digits 0`;f]),
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[el 1 z;el 2 z] THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[edwards_scalar_start_state;edwards_scalar_resident_data;edwards_scalar_product_code] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[edwards_scalar_loop_state;EDWARDS_SCALAR_RESIDENT_LOOP;ARITH] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC framed]));;
