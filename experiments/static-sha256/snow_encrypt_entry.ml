(* Snow copies an empty input through libc and retains the native writer arguments. *)
let CANDIDATE_SNOW_ENCRYPT_EMPTY_ENTRY =
  let copy = SPECL [`pc+306928`;`dst:int64`;`src:int64`;`word(pc+84):int64`] CANDIDATE_SNOW_MEMCPY_EMPTY in
  prove
  (`!pc sp key nonce ad src dst cap lr. aligned 16 sp /\
     ALLPAIRS nonoverlapping [(sp,608)] [(word pc,1040);(word(pc+306928),188)]
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) aead_noise_encrypt_mc /\ read PC s = word pc /\
            aligned_bytes_loaded s (word(pc+306928)) snow_memcpy_mc /\ read SP s = word_add sp (word 608) /\
            C_ARGUMENTS [key;nonce;ad;word 32;src;word 0;dst;cap] s /\ read X30 s = lr)
       (\s. read PC s = word(pc+84) /\ read SP s = sp /\ read X29 s = word_add sp (word 512) /\
            read X19 s = word 0 /\ read X20 s = dst /\ read X21 s = cap /\ read X22 s = word 32 /\
            read X23 s = ad /\ read X24 s = key /\ read X25 s = nonce /\ read X26 s = word_add sp (word 128) /\
            read (memory :> bytes64(word_add sp (word 520))) s = lr)
       (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 512),96)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALLPAIRS;ALL;SOME_FLAGS;SNOW_MEMCPY_IMAGE] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_NOISE_ENCRYPT_EXEC (1--11) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `~(v < 0)`;WORD_SUB_0]) THEN ARM_STEPS_TAC AEAD_NOISE_ENCRYPT_EXEC (12--21) THEN
    MP_TAC(REWRITE_RULE[SOME_FLAGS;SNOW_MEMCPY_IMAGE] copy) THEN ARM_BIGSTEP_TAC AEAD_NOISE_ENCRYPT_EXEC "s22" THEN
    TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
