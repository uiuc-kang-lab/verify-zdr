(* The public-key adapter has returned. The selected client mixes its exact
   32 bytes into the old transcript, then calls DH with its two original pointers. *)
let CANDIDATE_CLIENT_WRITER_PUBLIC_MIX =
 let sp=`word_add ms(word 544):int64` in
 let local n=vsubst[mk_small_numeral n,`n:num`] `word_add ms(word n):int64` in
 let pc=`0x3849a4` and recvr=`receiver:int64` and sta=`state:int64` in
 let seq=[SPECL[pc;sp;recvr;sta]CLIENT_NOISE_WRITER_PUBLIC_HASH_CALL;
          SPECL[`ms:int64`;recvr;`obj:int64`;local 592;`word_add state(word 32):int64`;local 560;
                `prior:int256`;`pub:int256`;`word(0x3849a4+84):int64`]CANDIDATE_CLIENT_INITIAL_SHA_WORDS;
          SPECL[pc;sp;recvr;`raw:int64`;`peer:int64`]CLIENT_NOISE_WRITER_DH_CALL] in
 let rules=[client_initial_sha_layout;client_initial_sha_domain;C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;
            GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ALLPAIRS;ALL;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
            MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] @
  map fst [CLIENT_NOISE_WRITER_EXEC;CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;
           CLIENT_SHA_RESULT_EXEC;CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
 let red=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
 let call n th=let h=REWRITE_RULE rules(CONV_RULE red(REWRITE_RULE rules th)) in MP_TAC h THEN
   (if is_imp(concl h) then ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] else ALL_TAC) THEN ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 GEN_ALL(prove(vsubst[sp,`sp:int64`]
   `client_initial_sha_layout ms receiver obj (word_add sp(word 48)) (word_add state(word 32)) (word_add sp(word 16)) /\
    ALLPAIRS nonoverlapping [(ms,544);(obj,105);(word_add sp(word 48),32)] [(word 0x3849a4,784)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word 0x3849a4) client_noise_writer_mc /\ client_initial_sha_domain receiver obj s /\
          read PC s=word(0x3849a4+56) /\ read SP s=sp /\ read X29 s=word_add sp(word 304) /\ read X19 s=state /\
          read X21 s=receiver /\ read X23 s=raw /\ read X22 s=peer /\
          read(memory :> bytes256(word_add state(word 32))) s=prior /\ read(memory :> bytes256(word_add sp(word 16))) s=pub)
     (\s. read PC s=word 0x513550 /\ read X30 s=word(0x3849a4+104) /\ read SP s=sp /\
          read X8 s=word_add sp(word 224) /\ C_ARGUMENTS [receiver;raw;peer] s /\
          read(memory :> bytes256(word_add sp(word 48))) s=noise_handshake_public_hash prior pub /\
          read(memory :> bytes256(word_add sp(word 16))) s=pub /\ client_initial_sha_domain receiver obj s)
     (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(ms,544);memory :> bytes(word_add sp(word 48),32);memory :> bytes(obj,105)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC rules THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   MAP_EVERY (fun(n,t)->call n t)(zip ["s1";"s2";"s3"] seq) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
