(* From the actual HKDF return, the only inputs to the emitted record are the
   pending public key, the derived keys, and the two halves of the transcript. *)
let client_writer_crypto_regions = new_definition
 `client_writer_crypto_regions:(int64#num)list =
    [(word 0x3849a4,784);(word 0x382790,260);(word 0x5138c8,228);(word 0x514518,12);(word 0x5149b8,1040);
     (word 0x51711c,572);(word 0x5179e0,292);(word 0x517b3c,8);(word 0x517b04,56);(word 0x517b44,292);
     (word 0x51736c,908);(word 0x5169f0,872);(word 0x5163d8,264);(word 0x56c2f0,188);(word 0x5167b0,576);
     (word 0x517c68,96);(word 0x201200,16);(word 0x22e340,32);(word 0x5f0d50,48);(word 0x5f0d70,8);
     (word 0x5f0d78,8);(word 0x51372c,164);(word 0x514eb4,36);(word 0x514dd8,220);(word 0x514ed8,492);
     (word 0x51a1fc,7880);(word 0x56c480,128);(word 0x5f0ca0,72);(word 0x5f0cd0,8);(word 0x5f0cd8,8);
     (word 0x5f0ce0,8);(word 0x22e2e0,16);(word 0x22e2f0,16);(word 0x201710,16)]`;;

let client_writer_record_layout = new_definition
 `client_writer_record_layout bs receiver hashobj cipherobj state dst <=>
    aligned 16 bs /\ val(word_add bs(word 608):int64)+544 < 2 EXP 64 /\ val(hashobj:int64)+105 < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(bs,1520);(hashobj,105);(cipherobj,32);(state,64);(dst,48)]
      (CONS (receiver,64) client_writer_crypto_regions) /\
    PAIRWISE nonoverlapping [(bs,1520);(hashobj,105);(cipherobj,32);(state,64);(dst,48)]`;;

let CANDIDATE_CLIENT_WRITER_SEALED_RECORD =
 let loc n=vsubst[mk_small_numeral n,`n:num`] `word_add bs(word n):int64` in
 let recvr=`receiver:int64` and obj=`cipherobj:int64` and key=`key:int256` and dst=`dst:int64` in
 let mixed=`word_join (hi:int128) (lo:int128):int256` and tag=`snow_handshake_tag key (word 0) lo hi` in
 let start=INST[loc 1040,`asp:int64`;obj,`obj:int64`;mixed,`mixed:int256`](SPEC_ALL CANDIDATE_CLIENT_WRITER_SNOW_LIVE_CALL) in
 let reg n=mk_const("X"^string_of_int n,[]) and regs=[19;20;21;22;24;25;26;28;29] in
 let i=`i:num` in let bank=mk_abs(i,itlist(fun n rest->mk_cond(mk_eq(i,mk_small_numeral n),
   (match n with 20 -> `word 0:int64` | 25 -> obj | 28 -> `word 0x514518:int64` | _ -> list_mk_icomb "read"[reg n;`s1:armstate`]),rest)) regs `word 0:int64`) in
 let cipher=SPECL[loc 432;obj;key;`word 0:int64`;loc 1200;loc 1455;loc 1360;`word 16:int64`;`lo:int128`;
       `hi:int128`;`word(0x5138c8+116):int64`;bank]CLIENT_SNOW_ENCRYPT_HANDSHAKE_WRITER_ABI in
 let finish=INST[loc 608,`ms:int64`;mixed,`mixed:int256`;tag,`tag:int128`] (SPEC_ALL CANDIDATE_CLIENT_WRITER_SNOW_RETURN) in
 let rules=[client_writer_record_layout;client_writer_crypto_regions;client_writer_cipher_separation;client_writer_transcript_layout;
   client_sha_tag_layout;client_initial_sha_domain;client_snow_encrypt_return_layout;client_snow_encrypt_return_code;
   client_snow_encrypt_writer_regs;client_seal_layout;client_seal_domain;C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;
   GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ALL;ALLPAIRS;PAIRWISE;SOME_FLAGS;
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;
   WORD_RULE `word_sub (word_add b (word 432):int64) (word 432)=b`;
   WORD_RULE `word_sub (word_add b (word 432):int64) (word 272)=word_add b(word 160)`;
   WORD_RULE `word_sub (word_add b (word 432):int64) (word 112)=word_add b(word 320)`;
   WORD_RULE `word_sub (word_add b (word 432):int64) (word 96)=word_add b(word 336)`] @
   map fst [CLIENT_NOISE_WRITER_EXEC;CLIENT_NOISE_DROP_EXEC;CLIENT_WRITER_SEAL_EXEC;CLIENT_SNOW_CIPHER_SET_EXEC;CLIENT_SNOW_ENCRYPT_EXEC;
    CLIENT_AEAD_DETACHED_ENCRYPT_EXEC;CANDIDATE_POLY_BLOCK_EXEC;POLY_PROC_EXEC;AEAD_POLY_FINALIZE_EXEC;CANDIDATE_POLY_FINAL_EXEC;
    CLIENT_AEAD_STREAM_START_EXEC;CANDIDATE_CHACHA_BULK_OUTPUT_EXEC;AEAD_STREAM_DROP_EXEC;CANDIDATE_CHACHA_SAVE_EXEC;
    CANDIDATE_POLY_KEY_EXEC;CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;
    CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
 let norm t=REWRITE_RULE rules(CONV_RULE client_seal_red(REWRITE_RULE rules t)) in
 let call n t=let h=norm t in MP_TAC h THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
 GEN_ALL(prove(vsubst[loc 1152,`sp:int64`;mixed,`mixed:int256`;tag,`tag:int128`]
   `client_writer_record_layout bs receiver hashobj cipherobj state dst
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word 0x3849a4) client_noise_writer_mc /\ aligned_bytes_loaded s (word 0x382790) client_noise_drop_mc /\
          client_initial_sha_domain receiver hashobj s /\ client_seal_domain receiver cipherobj s /\ client_snow_encrypt_return_code s /\
          aligned_bytes_loaded s (word 0x56c2f0) candidate_memcpy_mc /\
          aligned_bytes_loaded s (word 0x5167b0) candidate_chacha_block_mc /\ aligned_bytes_loaded s (word 0x517c68) candidate_poly_key_mc /\
          read(memory :> bytes128(word 0x201200)) s=word 0x6b20657479622d323320646e61707865 /\
          read PC s=word(0x3849a4+220) /\ read SP s=sp /\ read X19 s=state /\ read X20 s=dst /\
          read X21 s=receiver /\ read X29 s=word_add sp(word 304) /\ read(memory :> bytes64(word_add sp(word 312))) s=lr /\
          read(memory :> bytes256(word_add sp(word 16))) s=pub /\ read(memory :> bytes256(word_add sp(word 48))) s=mixed /\
          read(memory :> bytes256(word_add sp(word 144))) s=ck /\ read(memory :> bytes256(word_add sp(word 176))) s=key)
     (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 368) /\ read X0 s=word 1 /\
          read(memory :> bytes256 dst) s=pub /\ read(memory :> bytes128(word_add dst(word 32))) s=tag /\
          read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state(word 32))) s=noise_handshake_transcript_hash mixed tag /\
          read(memory :> bytes256 cipherobj) s=word 0 /\ read(memory :> bytes512(word_add sp(word 48))) s=word 0 /\
          read(memory :> bytes256(word_add sp(word 112))) s=word 0)
     (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(bs,1520);memory :> bytes(hashobj,105);memory :> bytes(cipherobj,32);
                 memory :> bytes(dst,48);memory :> bytes(state,64)])`,
   REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   call "s1" start THEN
   FIRST_ASSUM(fun th->if is_eq(concl th) && rhs(concl th)=mixed && vfree_in `s1:armstate` (concl th) then
     STRIP_ASSUME_TAC(CONV_RULE(READ_MEMORY_SPLIT_CONV 1 THENC NUM_REDUCE_CONV THENC
       DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) th) else failwith "transcript halves") THEN
   call "s2" cipher THEN call "s3" finish THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

let CLIENT_WRITER_SEALED_RECORD_LAYOUT = prove
 (`client_writer_record_layout (word 0x62000000) (word 0x62010000) (word 0x62020000)
                             (word 0x62030000) (word 0x62040000) (word 0x62050000)`,
  REWRITE_TAC[client_writer_record_layout;client_writer_crypto_regions;PAIRWISE;ALLPAIRS;ALL;
    aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN REWRITE_TAC[]);;
