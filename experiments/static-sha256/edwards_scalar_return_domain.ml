(* X19 and the eight spilled callee/return registers live above the scalar
   temporaries. They survive the first sum, the counter setup and each round. *)
let edwards_scalar_saved_frame =
 `MAYCHANGE[X18;X20;X21;X22;X23;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE[memory :> bytes(deep,576);memory :> bytes(word_add sp (word 1344),608)]`;;
let edwards_scalar_saved_state = mk_abs(`s:armstate`,mk_conj(`read X19 s=out`,edwards_save_slots edwards_scalar_slots));;
let EDWARDS_SCALAR_RETURN_DATA_STABLE =
 let f=edwards_scalar_saved_frame in let writes=`[(deep:int64,576);(word_add sp (word 1344),608)]` in
 let get=dalek_framed_read f dalek_power_abi writes `memory :> bytes64 p` `8`
 and reg=edwards_copy_read_reg f dalek_power_abi `X19` in
 GEN_ALL(prove(mk_imp(`edwards_scalar_loop_layout sp deep`,vsubst[f,`fr:armstate->armstate->bool`;edwards_scalar_saved_state,`D:armstate->bool`]
   `!s t:armstate. D s /\ fr s t ==> D t`),BETA_TAC THEN REWRITE_TAC[edwards_scalar_loop_layout;ALL;ALLPAIRS] THEN
   STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC reg THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   MAP_EVERY(fun(_,j)->MP_TAC(INST[edwards_select_offset `sp:int64` j,`p:int64`]get) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC])edwards_scalar_slots THEN ASM_REWRITE_TAC[]));;
