(* At the writer's actual call to HKDF the pending symmetric-state hash has
   already incorporated the public key and resides in the caller's stack. *)
let client_writer_kdf_record_layout = new_definition
 `client_writer_kdf_record_layout bs receiver hashobj cipherobj state dst <=>
    client_writer_record_layout bs receiver hashobj cipherobj state dst /\
    client_hkdf_layout (word_add bs(word 256)) receiver hashobj (word_add bs(word 1296)) state (word_add bs(word 1232)) /\
    ALLPAIRS nonoverlapping [(bs,1520);(hashobj,105);(cipherobj,32);(state,64);(dst,48)]
      [(word 0x384cb4,272);(word 0x384dc4,292);(word 0x5139ac,12);(word 0x512e70,24)]`;;

let CANDIDATE_CLIENT_WRITER_HKDF_RECORD =
 let loc n=vsubst[mk_small_numeral n,`n:num`] `word_add bs(word n):int64` in
 let pair=`noise_hkdf_sha256 oldck msg` in
 let first=vsubst[pair,`pair:num#num`] `word(FST(pair:num#num)):int256` and second=vsubst[pair,`pair:num#num`] `word(SND(pair:num#num)):int256` in
 let mix=`word_join (hi:int128) (lo:int128):int256` in
 let h=INST[loc 256,`ms:int64`;`hashobj:int64`,`obj:int64`;loc 1296,`result:int64`;`state:int64`,`ck:int64`;
    loc 1232,`data:int64`;`oldck:int256`,`key:int256`;loc 1456,`fp:int64`;`word(0x3849a4+220):int64`,`lr:int64`;
    `state:int64`,`x19:int64`;`dst:int64`,`x20:int64`] (SPEC_ALL CANDIDATE_CLIENT_HKDF_PAIR) in
 let outer=INST[first,`ck:int256`;second,`key:int256`] (SPEC_ALL CANDIDATE_CLIENT_WRITER_SEALED_RECORD) in
 let rules=[client_writer_kdf_record_layout;client_writer_record_layout;client_writer_crypto_regions;client_hkdf_layout;
    client_hmac_domain;client_initial_sha_domain;client_seal_domain;client_snow_encrypt_return_code;SHA_STREAM_CODE_IMAGE;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ALL;ALLPAIRS;PAIRWISE;C_ARGUMENTS;SOME_FLAGS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
    MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS] @ map fst
   [CLIENT_HKDF_EXEC;CLIENT_HMAC_EXEC;CLIENT_WIPE_EXEC;CLIENT_CLEAR_BYTES_EXEC;CLIENT_NOISE_WRITER_EXEC;CLIENT_NOISE_DROP_EXEC;
    CLIENT_WRITER_SEAL_EXEC;CLIENT_SNOW_CIPHER_SET_EXEC;CLIENT_SNOW_ENCRYPT_EXEC;CLIENT_AEAD_DETACHED_ENCRYPT_EXEC;
    CANDIDATE_POLY_BLOCK_EXEC;POLY_PROC_EXEC;AEAD_POLY_FINALIZE_EXEC;CANDIDATE_POLY_FINAL_EXEC;CLIENT_AEAD_STREAM_START_EXEC;
    CANDIDATE_CHACHA_BULK_OUTPUT_EXEC;AEAD_STREAM_DROP_EXEC;CANDIDATE_CHACHA_SAVE_EXEC;CANDIDATE_POLY_KEY_EXEC;
    CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;CANDIDATE_COMPRESS_EXEC;
    CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
 let red=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
 let call i t=let q=REWRITE_RULE rules(CONV_RULE red(REWRITE_RULE rules t)) in
   MP_TAC q THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC)
    ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC);ALL_TAC] THEN
   ARM_BIGSTEP_TAC CLIENT_HKDF_EXEC i THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 GEN_ALL(prove(vsubst[loc 1152,`sp:int64`;mix,`mixed:int256`;first,`nextck:int256`;second,`cipherkey:int256`]
   `LENGTH msg=32 /\ client_writer_kdf_record_layout bs receiver hashobj cipherobj state dst
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0x384cb4) client_hkdf_mc /\ client_hmac_domain receiver hashobj s /\
           aligned_bytes_loaded s (word 0x3849a4) client_noise_writer_mc /\ aligned_bytes_loaded s (word 0x382790) client_noise_drop_mc /\
           client_seal_domain receiver cipherobj s /\ client_snow_encrypt_return_code s /\
           aligned_bytes_loaded s (word 0x56c2f0) candidate_memcpy_mc /\ aligned_bytes_loaded s (word 0x5167b0) candidate_chacha_block_mc /\
           aligned_bytes_loaded s (word 0x517c68) candidate_poly_key_mc /\
           read(memory :> bytes128(word 0x201200)) s=word 0x6b20657479622d323320646e61707865 /\
           read PC s=word 0x384cb4 /\ read X30 s=word(0x3849a4+220) /\ read SP s=sp /\
           C_ARGUMENTS [word_add sp(word 144);receiver;state;word_add sp(word 80);word 32] s /\ read X19 s=state /\ read X20 s=dst /\
           read X21 s=receiver /\ read X29 s=word_add sp(word 304) /\ read(memory :> bytes64(word_add sp(word 312))) s=lr /\
           read(memory :> bytes256 state) s=oldck /\ read(memory :> bytes(word_add sp(word 80),32)) s=num_of_bytelist msg /\
           read(memory :> bytes256(word_add sp(word 16))) s=pub /\ read(memory :> bytes256(word_add sp(word 48))) s=mixed)
      (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 368) /\ read X0 s=word 1 /\
           read(memory :> bytes256 dst) s=pub /\ read(memory :> bytes128(word_add dst(word 32))) s=snow_handshake_tag cipherkey (word 0) lo hi /\
           read(memory :> bytes256 state) s=nextck /\ read(memory :> bytes256(word_add state(word 32))) s=
              noise_handshake_transcript_hash mixed (snow_handshake_tag cipherkey (word 0) lo hi) /\
           read(memory :> bytes256 cipherobj) s=word 0 /\ read(memory :> bytes512(word_add sp(word 48))) s=word 0 /\
           read(memory :> bytes256(word_add sp(word 112))) s=word 0)
      (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(bs,1520);memory :> bytes(hashobj,105);memory :> bytes(cipherobj,32);
                  memory :> bytes(dst,48);memory :> bytes(state,64)])`,
   REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x384cb4) client_hkdf_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC rules THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   call "s1" h THEN call "s2" outer THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

let CLIENT_WRITER_HKDF_RECORD_LAYOUT = prove
 (`client_writer_kdf_record_layout (word 0x62000000) (word 0x62010000) (word 0x62020000)
                                 (word 0x62030000) (word 0x62040000) (word 0x62050000)`,
  REWRITE_TAC[client_writer_kdf_record_layout;client_writer_record_layout;client_writer_crypto_regions;client_hkdf_layout;
    PAIRWISE;ALLPAIRS;ALL;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN REWRITE_TAC[]);;
