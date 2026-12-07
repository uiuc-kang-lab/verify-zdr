(* At the client writer's seal return, both the public key and the tag are
   live in its own frame. Follow the real 32+16 SHA and all the way to RET. *)
let client_writer_transcript_layout = new_definition
 `client_writer_transcript_layout (ms:int64) receiver obj state dst <=>
    client_sha_tag_layout ms receiver obj (word_add ms(word 800)) (word_add ms(word 592)) (word_add ms(word 752)) /\
    ALLPAIRS nonoverlapping [(ms,912);(state,64);(dst,48);(obj,105)] [(word 0x3849a4,784);(word 0x382790,260)] /\
    ALLPAIRS nonoverlapping [(ms,912)] [(obj,105);(state,64);(dst,48)] /\ nonoverlapping(state,64)(dst,48)`;;

let CANDIDATE_CLIENT_WRITER_TRANSCRIPT_RETURN =
 let sp=`word_add ms(word 544):int64` in
 let local n=vsubst[mk_small_numeral n,`n:num`] `word_add ms(word n):int64` in
 let pc=`0x3849a4` and mixed=`mixed:int256` and tag=`tag:int128` in
 let rules=[client_writer_transcript_layout;client_sha_tag_layout;client_initial_sha_domain;C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;
            GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ALLPAIRS;ALL;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
            MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] @
  map fst [CLIENT_NOISE_WRITER_EXEC;CLIENT_NOISE_DROP_EXEC;CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;
           CLIENT_SHA_RESULT_EXEC;CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
 let red=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
 let sequence=[SPECL[pc;sp;`receiver:int64`]CLIENT_NOISE_WRITER_TAG_HASH_CALL;
     SPECL[`ms:int64`;`receiver:int64`;`obj:int64`;local 800;local 592;local 752;mixed;tag;`word(0x3849a4+308):int64`]
        CANDIDATE_CLIENT_SHA_TRANSCRIPT_TAG;
     SPECL[sp;`state:int64`;`dst:int64`;`pub:int256`;tag;`ck:int256`;`noise_handshake_transcript_hash mixed tag`;`lr:int64`]
        CANDIDATE_CLIENT_WRITER_EMIT_RETURN] in
 let call n th=let h=REWRITE_RULE rules(CONV_RULE red(REWRITE_RULE rules th)) in MP_TAC h THEN
   (if is_imp(concl h) then ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] else ALL_TAC) THEN ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 GEN_ALL(prove(vsubst[sp,`sp:int64`]
    `client_writer_transcript_layout ms receiver obj state dst ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0x3849a4) client_noise_writer_mc /\ aligned_bytes_loaded s (word 0x382790) client_noise_drop_mc /\
           client_initial_sha_domain receiver obj s /\ read PC s=word(0x3849a4+276) /\ read SP s=sp /\
           read X29 s=word_add sp(word 304) /\ read X19 s=state /\ read X20 s=dst /\ read X21 s=receiver /\
           read(memory :> bytes64(word_add sp(word 312))) s=lr /\ read(memory :> bytes256(word_add sp(word 16))) s=pub /\
           read(memory :> bytes256(word_add sp(word 48))) s=mixed /\ read(memory :> bytes256(word_add sp(word 144))) s=ck /\
           read(memory :> bytes128(word_add sp(word 208))) s=tag)
      (\s. read PC s=lr /\ read X30 s=lr /\ read X0 s=word 1 /\ read SP s=word_add sp(word 368) /\
           read(memory :> bytes256 dst) s=pub /\ read(memory :> bytes128(word_add dst(word 32))) s=tag /\
           read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state(word 32))) s=noise_handshake_transcript_hash mixed tag /\
           read(memory :> bytes512(word_add sp(word 48))) s=word 0 /\ read(memory :> bytes256(word_add sp(word 112))) s=word 0)
      (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(ms,912);memory :> bytes(obj,105);memory :> bytes(dst,48);memory :> bytes(state,64)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC rules THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   MAP_EVERY (fun(n,t)->call n t)(zip ["s1";"s2";"s3"] sequence) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
