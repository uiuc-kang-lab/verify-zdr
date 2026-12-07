(* Start at the physical return from HKDF, then pass the exact derived key,
   transcript buffer and tag destination to the client's native Snow cipher. *)
let CANDIDATE_CLIENT_WRITER_SNOW_ENCRYPT_CALL =
 let sp=`word_add asp(word 112):int64` in
 let local n=vsubst[mk_small_numeral (112+n),`n:num`] `word_add asp(word n):int64` in
 let pc=`0x3849a4` in
 let seq=[SPECL[pc;sp;`receiver:int64`;`key:int256`]CLIENT_NOISE_WRITER_SEAL_CALL;
     SPECL[`asp:int64`;`receiver:int64`;`obj:int64`;local 112;local 48;local 303;local 208;`key:int256`;
           `word(0x3849a4+276):int64`]CANDIDATE_CLIENT_SEAL_EMPTY_ENCRYPT_CALL] in
 let rules=fst CLIENT_NOISE_WRITER_EXEC::client_seal_rules in
 let call n t=let h=REWRITE_RULE rules(CONV_RULE client_seal_red(REWRITE_RULE rules t)) in
   MP_TAC h THEN (if is_imp(concl h) then ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ALL_TAC] else ALL_TAC) THEN ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 GEN_ALL(prove(vsubst[sp,`sp:int64`]
   `client_seal_layout asp receiver obj (word_add sp(word 112)) (word_add sp(word 208)) /\
    ALLPAIRS nonoverlapping [(sp,224)] [(word 0x3849a4,784);(word 0x5138c8,228);(word 0x514518,12);
      (receiver,64);(word 0x5f0d50,48);(word 0x5f0d70,8);(word 0x5f0d78,8);(word 0x22e340,32)] /\
    ALLPAIRS nonoverlapping [(asp,112);(obj,32)] [(word_add sp(word 48),32);(word 0x3849a4,784)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word 0x3849a4) client_noise_writer_mc /\ client_seal_domain receiver obj s /\
          read PC s=word(0x3849a4+220) /\ read SP s=sp /\ read X29 s=word_add sp(word 304) /\ read X21 s=receiver /\
          read(memory :> bytes256(word_add sp(word 48))) s=mixed /\ read(memory :> bytes256(word_add sp(word 176))) s=key)
     (\s. read PC s=word 0x5149b8 /\ read X30 s=word(0x5138c8+116) /\ read SP s=asp /\
          C_ARGUMENTS [obj;word 0;word_add sp(word 48);word 32;word_add sp(word 303);word 0;word_add sp(word 208);word 16] s /\
          read(memory :> bytes256 obj) s=key /\ read(memory :> bytes256(word_add sp(word 48))) s=mixed /\
          read(memory :> bytes128(word_add sp(word 208))) s=word 0 /\
          read(memory :> bytes64(word_add asp(word 24))) s=word(0x3849a4+276))
     (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
      MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(asp,120);memory :> bytes(obj,32);
                   memory :> bytes(word_add sp(word 112),32);memory :> bytes(word_add sp(word 208),16)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   MAP_EVERY (fun(n,t)->call n t)(zip ["s1";"s2"] seq) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
