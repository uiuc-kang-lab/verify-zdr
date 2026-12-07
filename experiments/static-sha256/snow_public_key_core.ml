(* Keep the physical ChaCha words alongside the numerical Poly1305 key.
   The stream call updates only the block counter in its first 64 bytes. *)
let CANDIDATE_SNOW_OPEN_KEY_AND_CORE =
 let sp=`sp:int64` in let at n=mk_binop `word_add:int64->int64->int64` sp
       (mk_comb(`word:num->int64`,mk_small_numeral n)) in
 let v=`snow_chacha_initial k nonce` in
 let rules=[ALL;ALLPAIRS;SOME_FLAGS;C_ARGUMENTS;SNOW_STREAM_BLOCK_IMAGE;SNOW_STREAM_BULK_IMAGE;SNOW_POLY_KEY_IMAGE;
   AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
   SNOW_CHACHA_INITIAL_COUNTER;WORD_ADD_0;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
   WORD_RULE `word_sub (word_sub sp (word 96)) (word 176):int64=word_sub sp (word 272)`;
   WORD_RULE `word_sub (word_sub sp (word 96)) (word 16):int64=word_sub sp (word 112)`;
   WORD_RULE `word_add (word_sub sp (word 96)) (word 96):int64=sp`] in
 let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
 let beginth=INST[`0xb41eac`,`pc:num`](SPEC_ALL CANDIDATE_SNOW_DECRYPT_BLOCK_ZERO_READY) in
 let stream=REWRITE_RULE[CANDIDATE_CHACHA20_SCALAR_FMOV](SPECL
     [`word_sub sp (word 96):int64`;at 320;at 464;v;`word 0xb420d4:int64`] CANDIDATE_SNOW_STREAM_BLOCK_ZERO_WITH_FMOV) in
 let finish=INST[mk_comb(`snow_key_raw`,v),`raw:int128`;mk_comb(`snow_key_pad`,v),`pad:int128`](SPEC_ALL CANDIDATE_SNOW_DECRYPT_POLY_INIT) in
 let apply state th=MP_TAC(norm th) THEN ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
   ARM_BIGSTEP_TAC AEAD_NOISE_DECRYPT_EXEC state THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
 prove
 (`!sp key k nonce. aligned 16 sp /\
     ALLPAIRS nonoverlapping [(word_sub sp (word 272),784)]
        [(word 0xb41eac,1156);(word 0xb44cd4,908);(word 0xb44358,872);(word 0xb44118,576);
         (word 0xb452e8,96);(word 0x2002f0,16);(key,32)]
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0xb41eac) aead_noise_decrypt_mc /\ read PC s=word 0xb41f14 /\
           aligned_bytes_loaded s (word 0xb44cd4) aead_stream_apply_mc /\
           aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\
           aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
           aligned_bytes_loaded s (word 0xb452e8) candidate_poly_key_mc /\ read SP s=sp /\
           read X29 s=word_add sp (word 512) /\ read X25 s=key /\ read X26 s=nonce /\
           read X27 s=word_add sp (word 132) /\ read X28 s=word_add sp (word 320) /\
           read(memory :> bytes256 key)s=k /\
           read(memory :> bytes128(word 0x2002f0))s=word 0x6b20657479622d323320646e61707865)
      (\s. read PC s=word 0xb420e0 /\ aead_poly_limbs (word_add sp (word 132)) 16 s =
                 poly1305_key_words(snow_key_raw(snow_chacha_initial k nonce)) /\
           aead_poly_limbs (word_add sp (word 132)) 36 s=(word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32) /\
           aead_poly_pad (word_add sp (word 132))s=snow_poly_pad_words(snow_key_pad(snow_chacha_initial k nonce)) /\
           read(memory :> bytes128(word_add sp (word 320)))s=word 0x6b20657479622d323320646e61707865 /\
           read(memory :> bytes256(word_add sp (word 336)))s=k /\
           read(memory :> bytes32(word_add sp (word 368)))s=word 1 /\
           read(memory :> bytes32(word_add sp (word 372)))s=word 0 /\
           read(memory :> bytes64(word_add sp (word 376)))s=nonce)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X30] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(sp,512);memory :> bytes(word_sub sp (word 96),96);
                  memory :> bytes(word_sub sp (word 272),176);memory :> bytes(word_sub sp (word 112),16)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC rules THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN apply "s1" beginth THEN
  MP_TAC(norm(SPECL[at 320;`k:int256`;`nonce:int64`;`s1:armstate`] SNOW_CHACHA_INITIAL_WORDS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th->if is_eq(concl th) && type_of(rhs(concl th))=`:int64` && aconv(rhs(concl th))`word 0:int64`
    then STRIP_ASSUME_TAC(CONV_RULE(READ_MEMORY_SPLIT_CONV 1 THENC REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THENC
        NUM_REDUCE_CONV THENC DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV THENC WORD_REDUCE_CONV)th)
    else failwith "zero counter and nonce prefix") THEN
  apply "s2" stream THEN apply "s3" finish THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC);;
