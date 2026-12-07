(* X21 is initialized before the first selector. X20 is initialized at
   scalar offset 836 and survives every lower-window addition. *)
let edwards_scalar_keep_registers callee regs =
 let run=SPEC_ALL callee in let g,c=dest_imp(concl run) in let frame=rand c and s=`s:armstate` in
 let d=mk_abs(s,list_mk_conj(map(fun(r,v)->mk_eq(mk_icomb(mk_icomb(`read`,r),s),v))regs)) in
 let stable=prove(vsubst[frame,`fr:armstate->armstate->bool`;d,`D:armstate->bool`]
  `!s t:armstate. D s /\ fr s t ==> D t`,BETA_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun(r,_)->MP_TAC(edwards_copy_read_reg frame dalek_power_abi r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)regs THEN ASM_REWRITE_TAC[]) in
 GEN_ALL(DISCH g(BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable(UNDISCH run)))));;
let CANDIDATE_EDWARDS_SCALAR_FIRST_LOOKUP_LIVE =
 let select=edwards_scalar_keep_registers CANDIDATE_EDWARDS_SCALAR_SIGNED_LOOKUP [`X21`,`word_add sp (word 1792):int64`] in
 edwards_scalar_invoke_lookup_leaf select CANDIDATE_EDWARDS_SCALAR_FIRST_SELECT_CALL EDWARDS_SCALAR_FIRST_LOOKUP_DATA 824 `edwards_scalar_identity`;;
let edwards_scalar_add_live_dispatch first =
 let start,length=if first then 824,5 else 1440,4 in let f=if first then `MAYCHANGE[PC;X0;X1;X8;X20;X30] ,, MAYCHANGE[events]`
  else `MAYCHANGE[PC;X0;X1;X8;X30] ,, MAYCHANGE[events]` in
 let before=if first then `read X21 s=word_add sp (word 1792)`
  else `read X21 s=word_add sp (word 1792) /\ read X20 s=word_add sp (word 1632)` in
 GEN_ALL(prove(vsubst[f,`fr:armstate->armstate->bool`;mk_abs(`s:armstate`,before),`D:armstate->bool`;
   mk_small_numeral start,`start:num`;mk_small_numeral(start+4*length),`ret:num`]
 `pc=0xb47268 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+start) /\
         read SP s=sp /\ read X29 s=word_add sp (word 1952) /\ D s)
    (\s. read PC s=word 0xb46ff4 /\ read X30 s=word(pc+ret) /\ read SP s=sp /\
         read X8 s=word_add sp (word 1632) /\ read X0 s=word_add sp (word 1472) /\ read X1 s=word_add sp (word 1792) /\
         read X21 s=word_add sp (word 1792) /\ read X20 s=word_add sp (word 1632)) fr`,
 BETA_TAC THEN DISCH_THEN(fun loc->ARM_SIM_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--length) THEN
  REWRITE_TAC[loc;GSYM WORD_ADD;GSYM WORD_SUB] THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN TRY(CONV_TAC WORD_RULE))));;
let edwards_scalar_live_add first =
 let leaf=edwards_scalar_keep_registers CANDIDATE_EDWARDS_ADD_ABI
    [`X20`,`word_add caller_sp (word 1632):int64`;`X21`,`word_add caller_sp (word 1792):int64`] in
 edwards_scalar_add_return_leaf leaf (edwards_scalar_add_live_dispatch first) (if first then 844 else 1456);;
let CANDIDATE_EDWARDS_SCALAR_FIRST_ADD_LIVE = edwards_scalar_live_add true;;
let CANDIDATE_EDWARDS_SCALAR_LOWER_ADD_LIVE = edwards_scalar_live_add false;;
let CANDIDATE_EDWARDS_SCALAR_FIRST_ADDED_LIVE = edwards_scalar_add_selected
 CANDIDATE_EDWARDS_SCALAR_FIRST_LOOKUP_LIVE CANDIDATE_EDWARDS_SCALAR_FIRST_ADD_LIVE false;;
let CANDIDATE_EDWARDS_SCALAR_LOWER_ADDED_LIVE =
 let lookup=edwards_scalar_keep_registers CANDIDATE_EDWARDS_SCALAR_LOWER_LOOKUP
   [`X20`,`word_add sp (word 1632):int64`;`X21`,`word_add sp (word 1792):int64`] in
 edwards_scalar_add_selected lookup CANDIDATE_EDWARDS_SCALAR_LOWER_ADD_LIVE true;;
