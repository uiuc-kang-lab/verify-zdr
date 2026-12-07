(* The 16 authentication bytes at the linked Snow method return survive the
   key reset, the next SHA call, the previous state destructor and publication. *)
let client_writer_cipher_separation = new_definition
 `client_writer_cipher_separation (ms:int64) receiver hashobj cipherobj state dst <=>
    ALLPAIRS nonoverlapping [(cipherobj,32)] [(ms,912);(state,64);(dst,48);(hashobj,105);(receiver,48);
     (word 0x3849a4,784);(word 0x382790,260);(word 0x51372c,164);(word 0x514eb4,36);(word 0x514dd8,220);
     (word 0x514ed8,492);(word 0x51a1fc,7880);(word 0x56c2f0,188);(word 0x56c480,128);(word 0x5f0ca0,72);
     (word 0x5f0cd0,8);(word 0x5f0cd8,8);(word 0x5f0ce0,8);(word 0x22e2e0,16);(word 0x22e2f0,16);(word 0x201710,16)]`;;

let CANDIDATE_CLIENT_WRITER_SNOW_RETURN =
 let sp=`word_add ms(word 544):int64` and asp=`word_add ms(word 432):int64` in
 let local n=vsubst[mk_small_numeral n,`n:num`] `word_add ms(word n):int64` in
 let seq=[SPECL[asp;`receiver:int64`;`cipherobj:int64`;local 752;`state:int64`;`dst:int64`;`receiver:int64`;
     local 848;`word(0x3849a4+276):int64`;`tag:int128`]CANDIDATE_CLIENT_SEAL_EMPTY_RETIRE_RETURN;
     INST[`hashobj:int64`,`obj:int64`] (SPEC_ALL CANDIDATE_CLIENT_WRITER_TRANSCRIPT_RETURN)] in
 let rules=[client_writer_cipher_separation;client_writer_transcript_layout;client_sha_tag_layout;client_initial_sha_domain;
            MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS] @
  client_seal_rules @ map fst [CLIENT_NOISE_WRITER_EXEC;CLIENT_NOISE_DROP_EXEC;CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;
    CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
 let call n t=let h=REWRITE_RULE rules(CONV_RULE client_seal_red(REWRITE_RULE rules t)) in MP_TAC h THEN
   (if is_imp(concl h) then ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] else ALL_TAC) THEN ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 GEN_ALL(prove(vsubst[sp,`sp:int64`;asp,`asp:int64`]
   `client_writer_transcript_layout ms receiver hashobj state dst /\
    client_seal_layout asp receiver cipherobj (word 0x22e340) (word_add sp(word 208)) /\
    client_writer_cipher_separation ms receiver hashobj cipherobj state dst
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word 0x3849a4) client_noise_writer_mc /\
          aligned_bytes_loaded s (word 0x382790) client_noise_drop_mc /\ client_initial_sha_domain receiver hashobj s /\
          client_seal_domain receiver cipherobj s /\ read PC s=word(0x5138c8+116) /\ read SP s=asp /\ read X0 s=word 16 /\
          read X20 s=word 0 /\ read X25 s=cipherobj /\ read X28 s=word 0x514518 /\
          read(memory :> bytes64(word_add asp(word 24))) s=word(0x3849a4+276) /\
          read(memory :> bytes64(word_add asp(word 16))) s=word_add sp(word 304) /\
          read(memory :> bytes64(word_add asp(word 104))) s=state /\ read(memory :> bytes64(word_add asp(word 96))) s=dst /\
          read(memory :> bytes64(word_add asp(word 88))) s=receiver /\ read(memory :> bytes64(word_add sp(word 312))) s=lr /\
          read(memory :> bytes256(word_add sp(word 16))) s=pub /\ read(memory :> bytes256(word_add sp(word 48))) s=mixed /\
          read(memory :> bytes256(word_add sp(word 144))) s=ck /\ read(memory :> bytes128(word_add sp(word 208))) s=tag)
     (\s. read PC s=lr /\ read SP s=word_add sp(word 368) /\ read X30 s=lr /\ read X0 s=word 1 /\
          read(memory :> bytes256 dst) s=pub /\ read(memory :> bytes128(word_add dst(word 32))) s=tag /\
          read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state(word 32))) s=noise_handshake_transcript_hash mixed tag /\
          read(memory :> bytes256 cipherobj) s=word 0 /\ read(memory :> bytes512(word_add sp(word 48))) s=word 0 /\
          read(memory :> bytes256(word_add sp(word 112))) s=word 0)
     (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(ms,912);memory :> bytes(hashobj,105);memory :> bytes(cipherobj,32);
                 memory :> bytes(dst,48);memory :> bytes(state,64)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY (fun(n,t)->call n t)(zip ["s1";"s2"] seq) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
