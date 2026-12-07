(* From the first completed set to the next set, use the actual getter and
   its slice length. The preserved stack value is the original public field. *)
let CANDIDATE_PUBLIC_GET_AND_RETIRE =
  let pc=`0xb0ed6c` in
  let enter=SPECL [pc;`obj:int64`] CANDIDATE_PUBLIC_GETTER_CALL
  and get=SPECL [`0xb41ce0`;`obj:int64`;`word(0xb0ed6c+104):int64`] CANDIDATE_SNOW_PUBKEY
  and save=REWRITE_RULE[] (SPECL [pc;`sp:int64`;`obj:int64`;`public:int256`] CANDIDATE_PUBLIC_SNAPSHOT_RESET) in
  let images=[AEAD_FINAL_CODE_IMAGE `candidate_public_adapter_mc:byte list` CANDIDATE_PUBLIC_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `candidate_snow_pubkey_mc:byte list` CANDIDATE_SNOW_PUBKEY_EXEC] in
  let rules=C_ARGUMENTS::SOME_FLAGS::images in
  let rule=CONV_RULE (DEPTH_CONV NUM_ADD_CONV) in
  prove
   (`!sp obj public. aligned 16 sp /\ nonoverlapping (sp,112) (word 0xb0ed6c,312)
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word 0xb0ed6c) candidate_public_adapter_mc /\
            aligned_bytes_loaded s (word 0xb41ce0) candidate_snow_pubkey_mc /\ read PC s=word(0xb0ed6c+92) /\
            read SP s=sp /\ read X20 s=obj /\ read X21 s=word 0xb41bd0 /\ read X22 s=word 0xbae3e8 /\
            read(memory :> bytes64(word 0xbae428)) s=word 0xb41ce0 /\
            read(memory :> bytes256(word_add obj (word 32))) s=public)
       (\s. read PC s=word 0xb41bd0 /\ read X30 s=word(0xb0ed6c+140) /\
            C_ARGUMENTS [obj;word 0x202d38;word 32] s /\ read(memory :> bytes256(word_add sp (word 32))) s=public)
       (MAYCHANGE [PC;X0;X1;X2;X8;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE SOME_FLAGS ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 32),32)] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb0ed6c) candidate_public_adapter_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images;ALL_TAC] THEN
    MAP_EVERY (fun (n,th)->MP_TAC(rule(REWRITE_RULE rules th)) THEN
      TRY(ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC]) THEN ARM_BIGSTEP_TAC CANDIDATE_PUBLIC_ADAPTER_EXEC n THEN
      TRY(ASM_REWRITE_TAC[] THEN NO_TAC)) ["s1",enter;"s2",get;"s3",save] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
