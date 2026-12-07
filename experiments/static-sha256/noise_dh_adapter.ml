(* Snow uses a fat pointer in the Noise adapter. These are the two entries of
   its linked Dh25519 vtable, with the output tag laid out before its payload. *)
let candidate_dh_adapter_mc = define_word_list "candidate_dh_adapter_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_DH_ADAPTER_BIN")));;
let CANDIDATE_DH_ADAPTER_EXEC = ARM_MK_EXEC_RULE candidate_dh_adapter_mc;;

let CANDIDATE_DH_ADAPTER_CALL = prove
 (`!pc sp obj peer. aligned 16 sp /\ nonoverlapping (sp,64) (word pc,476)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_dh_adapter_mc /\ read PC s=word(pc+100) /\
         read SP s=sp /\ read X20 s=peer /\ read X21 s=obj /\ read X22 s=word 0xbae3e8 /\
         read (memory :> bytes64(word 0xbae438)) s=word 0xb41b34)
    (\s. read PC s=word 0xb41b34 /\ read X30 s=word(pc+136) /\ read SP s=sp /\
         C_ARGUMENTS [obj;peer;word 32;word_add sp (word 32);word 32] s /\
         read (memory :> bytes128(word_add sp (word 32))) s=word 0 /\
         read (memory :> bytes128(word_add sp (word 48))) s=word 0)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [Q0] ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 32),32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ARM_SIM_TAC CANDIDATE_DH_ADAPTER_EXEC (1--9));;

let CANDIDATE_DH_ADAPTER_RESET = prove
 (`!pc obj. pc = 0xb0ea80 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_dh_adapter_mc /\ read PC s=word(pc+136) /\
         read X21 s=obj /\ read X0 s=word 255 /\ read X23 s=word 0xb41bd0)
    (\s. read PC s=word 0xb41bd0 /\ read X30 s=word(pc+164) /\ read X20 s=word 0 /\
         C_ARGUMENTS [obj;word 0x202d38;word 32] s)
    (MAYCHANGE [PC;X0;X1;X2;X8;X20;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun phys -> REWRITE_TAC[C_ARGUMENTS] THEN
  ARM_SIM_TAC CANDIDATE_DH_ADAPTER_EXEC (1--7) THEN REWRITE_TAC[phys]) THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let CANDIDATE_DH_ADAPTER_SOME = prove
 (`!pc sp out shared lr. aligned 16 sp /\ nonoverlapping (sp,128) (out,33) /\
   ALLPAIRS nonoverlapping [(sp,128);(out,33)] [(word pc,476)] ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_dh_adapter_mc /\ read PC s=word(pc+164) /\
         read SP s=sp /\ read X19 s=out /\ read X20 s=word 0 /\
         noise_dh_lanes (word_add sp (word 32)) shared s /\
         read (memory :> bytes64(word_add sp (word 72))) s=lr)
    (\s. read PC s=lr /\ read SP s=word_add sp (word 128) /\
         read (memory :> bytes8 out) s=word 1 /\ noise_dh_lanes (word_add out (word 1)) shared s /\
         !i. i<32 ==> read (memory :> bytes8(word_add sp (word i))) s=word 0)
    (MAYCHANGE [PC;SP;X8;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE [Q0;Q1] ,,
     MAYCHANGE [memory :> bytes(sp,32);memory :> bytes(out,33)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;noise_dh_lanes;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ARM_SIM_TAC CANDIDATE_DH_ADAPTER_EXEC (1--44));;
