(* Convert the last completed Edwards point into the scalar multiplier's
   160-byte caller destination. Each field product uses the linked multiplier. *)
let edwards_scalar_output_schedule=[1468,0,0,3;1484,1,1,2;1500,2,2,3;1516,3,0,1];;
let edwards_scalar_product_call (start,dst,left,right) =
 let offset base n=if n=0 then base else mk_icomb(mk_icomb(`word_add:int64->int64->int64`,base),
   mk_icomb(`word:num->int64`,mk_small_numeral n)) in
 let precise=map(fun i->mk_small_numeral i)[start;start+16] in
 let inst=[hd precise,`lo:num`;el 1 precise,`hi:num`;offset `out:int64` (40*dst),`dst:int64`;
   offset `sp:int64` (1632+40*left),`left:int64`;offset `sp:int64` (1632+40*right),`right:int64`] in
 GEN_ALL(prove(vsubst inst
  `pc=0xb47268 ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+lo) /\
          read SP s=sp /\ read X19 s=out /\ read X20 s=word_add sp (word 1632))
     (\s. read PC s=word 0xb45f20 /\ read X30 s=word(pc+hi) /\ read X8 s=dst /\ read X0 s=left /\ read X1 s=right)
     (MAYCHANGE[PC;X0;X1;X8;X30] ,, MAYCHANGE[events])`,
  DISCH_THEN(fun loc->ARM_SIM_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--4) THEN
   REWRITE_TAC[loc;WORD_ADD_ASSOC_CONSTS;GSYM WORD_ADD;GSYM WORD_SUB;ARITH] THEN
   CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN TRY(CONV_TAC WORD_RULE))));;
let CANDIDATE_EDWARDS_SCALAR_OUTPUT_CALLS = map edwards_scalar_product_call edwards_scalar_output_schedule;;
let CANDIDATE_EDWARDS_SCALAR_RET =
 let s=`s:armstate` in let pre=mk_abs(s,mk_conj(
   `aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\ read PC s=word(pc+1532) /\ read SP s=sp`,
   edwards_save_slots edwards_scalar_slots)) and post=mk_abs(s,mk_conj(
   `read PC s=lr /\ read SP s=word_add sp (word 2016)`,edwards_save_arguments edwards_scalar_slots)) in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
   `aligned 16 (sp:int64) ==> ensures arm P Q
     (MAYCHANGE[PC;SP;X19;X20;X21;X22;X23;X28;X29;X30] ,, MAYCHANGE[events])`,
  DISCH_TAC THEN ARM_SIM_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--6) THEN REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH]));;
