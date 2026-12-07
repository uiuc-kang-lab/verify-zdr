(* The selected client links a separate 272-byte HKDF routine. *)
let client_hkdf_mc = define_word_list "client_hkdf_mc" (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_HKDF_BIN")));;
let CLIENT_HKDF_EXEC = ARM_MK_EXEC_RULE client_hkdf_mc;;

let CLIENT_HKDF_EXTRACT_CALL = prove
 (`!pc sp result receiver ck data n fp lr x19 x20. aligned 16 sp /\ nonoverlapping(word pc,272)(sp,160)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_hkdf_mc /\ read PC s=word pc /\ read SP s=word_add sp(word 160) /\
         C_ARGUMENTS [result;receiver;ck;data;n] s /\ read X29 s=fp /\ read X30 s=lr /\ read X19 s=x19 /\ read X20 s=x20)
    (\s. read PC s=word(pc+272) /\ read X30 s=word(pc+32) /\ read SP s=sp /\ read X29 s=word_add sp(word 128) /\
         read X19 s=receiver /\ read X20 s=result /\ C_ARGUMENTS [word_add sp(word 12);receiver;ck;data;n] s /\
         read(memory :> bytes64(word_add sp(word 128))) s=fp /\ read(memory :> bytes64(word_add sp(word 136))) s=lr /\
         read(memory :> bytes64(word_add sp(word 144))) s=x20 /\ read(memory :> bytes64(word_add sp(word 152))) s=x19)
    (MAYCHANGE [PC;SP;X0;X19;X20;X29;X30] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp(word 128),32)])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_HKDF_EXEC (1--8));;

let CLIENT_HKDF_EXPAND1_CALL = prove
 (`!pc sp receiver. aligned 16 sp /\ nonoverlapping(word pc,272)(sp,160)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_hkdf_mc /\ read PC s=word(pc+32) /\ read SP s=sp /\
         read X29 s=word_add sp(word 128) /\ read X19 s=receiver)
    (\s. read PC s=word(pc+272) /\ read X30 s=word(pc+64) /\
         C_ARGUMENTS [word_add sp(word 96);receiver;word_add sp(word 12);word_add sp(word 44);word 1] s /\
         read(memory :> bytes8(word_add sp(word 44))) s=word 1)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes8(word_add sp(word 44))])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_HKDF_EXEC (1--8));;

let CLIENT_HKDF_EXPAND2_CALL = prove
 (`!pc sp receiver result first. aligned 16 sp /\ nonoverlapping(word pc,272)(sp,160)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_hkdf_mc /\ read PC s=word(pc+64) /\ read SP s=sp /\
         read X29 s=word_add sp(word 128) /\ read X19 s=receiver /\ read X20 s=result /\
         read(memory :> bytes256(word_add sp(word 96))) s=first)
    (\s. read PC s=word(pc+272) /\ read X30 s=word(pc+104) /\
         C_ARGUMENTS [word_add result(word 32);receiver;word_add sp(word 12);word_add sp(word 48);word 33] s /\
         read(memory :> bytes256(word_add sp(word 48))) s=first /\ read(memory :> bytes8(word_add sp(word 80))) s=word 2)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp(word 48),33)])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;WORD_ADD_ASSOC_CONSTS] THEN
   ENSURES_INIT_TAC "s0" THEN MEMORY_SPLIT_TAC 0 THEN ARM_STEPS_TAC CLIENT_HKDF_EXEC (1--10) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;WORD_ADD_ASSOC_CONSTS] THEN
   CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let CLIENT_HKDF_WIPE_EXPAND2_CALL = prove
 (`!pc sp receiver. ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_hkdf_mc /\ read PC s=word(pc+104) /\ read SP s=sp /\ read X19 s=receiver)
    (\s. read PC s=word(pc+1633528) /\ read X30 s=word(pc+120) /\ C_ARGUMENTS [receiver;word_add sp(word 48);word 33] s)
    (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_HKDF_EXEC (1--4));;

let CLIENT_HKDF_RETURN_WIPE = prove
 (`!pc sp result first x19 x20 fp lr. aligned 16 sp /\ nonoverlapping(word pc,272)(sp,160) /\ nonoverlapping(word pc,272)(result,32) /\
      nonoverlapping(sp,160)(result,32)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_hkdf_mc /\ read PC s=word(pc+120) /\ read SP s=sp /\
         read X29 s=word_add sp(word 128) /\ read X20 s=result /\ read(memory :> bytes256(word_add sp(word 96))) s=first /\
         read(memory :> bytes64(word_add sp(word 128))) s=fp /\ read(memory :> bytes64(word_add sp(word 136))) s=lr /\
         read(memory :> bytes64(word_add sp(word 144))) s=x20 /\ read(memory :> bytes64(word_add sp(word 152))) s=x19)
    (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 160) /\ read X19 s=x19 /\ read X20 s=x20 /\ read X29 s=fp /\
         read(memory :> bytes256 result) s=first /\ read(memory :> bytes256(word_add sp(word 12))) s=word 0)
    (MAYCHANGE [PC;SP;X19;X20;X29;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(word_add sp(word 12),32);memory :> bytes(result,32)])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN MEMORY_SPLIT_TAC 0 THEN ARM_STEPS_TAC CLIENT_HKDF_EXEC (1--38) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
   (ASM_REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST ORELSE
    CONV_TAC(READ_MEMORY_SPLIT_CONV 5) THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]));;
