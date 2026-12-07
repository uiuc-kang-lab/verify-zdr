let CLIENT_HMAC_IPAD_WIPE_CALL = prove
 (`!pc sp receiver. ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_hmac_mc /\ read PC s=word(pc+116) /\ read SP s=sp /\ read X19 s=receiver)
    (\s. read PC s=word(pc+(0x5139ac-0x384dc4)) /\ read X30 s=word(pc+132) /\ C_ARGUMENTS [receiver;sp;word 64] s)
    (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_HMAC_EXEC (1--4) THEN CONV_TAC NUM_REDUCE_CONV);;

let CLIENT_HMAC_OPAD_WIPE_CALL = prove
 (`!pc sp receiver. ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_hmac_mc /\ read PC s=word(pc+132) /\ read SP s=sp /\ read X19 s=receiver)
    (\s. read PC s=word(pc+(0x5139ac-0x384dc4)) /\ read X30 s=word(pc+148) /\ C_ARGUMENTS [receiver;word_add sp(word 64);word 64] s)
    (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_HMAC_EXEC (1--4) THEN CONV_TAC NUM_REDUCE_CONV);;

let CLIENT_HMAC_RETURN = prove
 (`!pc sp fp lr x19 x20. aligned 16 sp /\ nonoverlapping(sp,192)(word pc,292)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_hmac_mc /\ read PC s=word(pc+148) /\ read SP s=sp /\
           read X29 s=word_add sp(word 160) /\ read(memory :> bytes64(word_add sp(word 160))) s=fp /\
           read(memory :> bytes64(word_add sp(word 168))) s=lr /\ read(memory :> bytes64(word_add sp(word 176))) s=x20 /\
           read(memory :> bytes64(word_add sp(word 184))) s=x19)
      (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 192) /\ read X29 s=fp /\
           read X19 s=x19 /\ read X20 s=x20 /\ read(memory :> bytes256(word_add sp(word 128))) s=word 0)
      (MAYCHANGE [PC;SP;X19;X20;X29;X30] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp(word 128),32)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CLIENT_HMAC_EXEC (1--36) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(READ_MEMORY_SPLIT_CONV 5) THEN CONV_TAC WORD_REDUCE_CONV THEN
  ASM_REWRITE_TAC[]);;

let CLIENT_WIPE_TAIL_CALL = prove
 (`!pc addr n. ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_wipe_mc /\ read PC s=word pc /\ read X1 s=addr /\ read X2 s=n)
    (\s. read PC s=word(pc+18446744073709548740) /\ C_ARGUMENTS [addr;n] s)
    (MAYCHANGE [PC;X0;X1] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_WIPE_EXEC (1--3));;

let CANDIDATE_CLIENT_WIPE_RETURN =
 let p=`0x5139ac` and q=`0x512e70` and addr=`addr:int64` in
 let seq=[SPECL[p;addr;`word n:int64`]CLIENT_WIPE_TAIL_CALL;
     SPECL[addr;`n:num`;q;`lr:int64`]CLIENT_CLEAR_BYTES_SUBROUTINE_CORRECT] in
 let rules=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;fst CLIENT_WIPE_EXEC;fst CLIENT_CLEAR_BYTES_EXEC;SOME_FLAGS] in
 let red=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
 let apply st t=let h=CONV_RULE red(REWRITE_RULE rules t) in MP_TAC h THEN
   (if is_imp(concl h) then ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] else ALL_TAC) THEN
   ARM_BIGSTEP_TAC CLIENT_WIPE_EXEC st THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 prove(`!addr n lr. n<2 EXP 63 /\ val addr+n<2 EXP 64 /\ nonoverlapping(word 0x5139ac,12)(addr,n) /\
     nonoverlapping(word 0x512e70,24)(addr,n)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0x5139ac) client_wipe_mc /\ aligned_bytes_loaded s (word 0x512e70) client_clear_bytes_mc /\
           read PC s=word 0x5139ac /\ read X1 s=addr /\ read X2 s=word n /\ read X30 s=lr)
      (\s. read PC s=lr /\ read(memory :> bytes(addr,n)) s=0)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(addr,n)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x5139ac) client_wipe_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC rules THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY (fun(n,t)->apply n t)(zip ["s1";"s2"] seq) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
