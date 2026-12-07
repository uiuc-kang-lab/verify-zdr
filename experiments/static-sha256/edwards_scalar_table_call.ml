(* The native scalar multiplier places the 1280-byte table at its aligned
   stack pointer. Registers X19 and X20 retain the eventual output and scalar. *)
let edwards_scalar_slots=[29,1952;30,1960;28,1968;23,1976;22,1984;21,1992;20,2000;19,2008];;
let CANDIDATE_EDWARDS_SCALAR_TABLE_CALL =
 let s=`s:armstate` in let pre=mk_abs(s,mk_conj(`aligned_bytes_loaded s (word pc) candidate_edwards_scalar_mul_mc /\
   read PC s=word pc /\ read SP s=word_add sp (word 2016) /\ read X0 s=point /\ read X1 s=seed /\ read X8 s=out`,
    edwards_save_arguments edwards_scalar_slots)) and post=mk_abs(s,mk_conj(`read PC s=word 0xb46b08 /\ read X30 s=word(pc+48) /\
    read SP s=sp /\ read X29 s=word_add sp (word 1952) /\ read X0 s=point /\ read X8 s=sp /\
    read X19 s=out /\ read X20 s=seed /\ read X21 s=word_add sp (word 1472)`,edwards_save_slots edwards_scalar_slots)) in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
   `pc=0xb47268 /\ aligned 16 sp /\ nonoverlapping(sp,2016)(word pc,1556) ==>
     ensures arm P Q (MAYCHANGE[PC;SP;X8;X19;X20;X21;X29;X30] ,,
       MAYCHANGE[memory :> bytes(word_add sp (word 1952),64)] ,, MAYCHANGE[events])`,
  DISCH_THEN(fun g->let loc,r=CONJ_PAIR g in STRIP_ASSUME_TAC r THEN ARM_SIM_TAC CANDIDATE_EDWARDS_SCALAR_EXEC (1--12) THEN
   REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH;loc;GSYM WORD_ADD;GSYM WORD_SUB] THEN
   CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN TRY(CONV_TAC WORD_RULE))));;
