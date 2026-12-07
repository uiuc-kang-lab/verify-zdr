(* Follow each wrapper from its initial payload copy through the scalar
   ChaCha block and Poly1305 initializer, with one frame for the nested calls. *)
let snow_derive_key decrypt =
  let ready,init,exec,mc,base,size,start,stop,off,live =
    if decrypt then
      CANDIDATE_SNOW_DECRYPT_BLOCK_ZERO_READY,CANDIDATE_SNOW_DECRYPT_POLY_INIT,AEAD_NOISE_DECRYPT_EXEC,
      `aead_noise_decrypt_mc:byte list`,0xb41eac,1156,104,564,132,
      `read X25 s = key /\ read X26 s = nonce /\ read X27 s = word_add sp (word 132) /\ read X28 s = word_add sp (word 320)`
    else
      CANDIDATE_SNOW_ENCRYPT_BLOCK_ZERO_READY,CANDIDATE_SNOW_ENCRYPT_POLY_INIT,AEAD_NOISE_ENCRYPT_EXEC,
      `aead_noise_encrypt_mc:byte list`,0xb42330,1040,84,536,128,`read X24 s = key /\ read X25 s = nonce` in
  let n = mk_small_numeral and iv = `snow_chacha_initial k nonce` in
  let sub = [mc,`mc:byte list`;n base,`pc:num`;n size,`size:num`;n start,`start:num`;
             n stop,`stop:num`;n off,`off:num`;mk_abs(`s:armstate`,live),`live:armstate->bool`] in
  let goal = vsubst sub
    `aligned 16 sp /\ chacha20_fmov_contract 0xb44118 /\
      ALLPAIRS nonoverlapping [(word_sub sp (word 272),784)]
        [(word pc,size);(word 0xb44cd4,908);(word 0xb44358,872);(word 0xb44118,576);(word 0xb452e8,96);
         (word 0x2002f0,16);(key,32)]
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) mc /\ read PC s = word(pc+start) /\
           aligned_bytes_loaded s (word 0xb44cd4) aead_stream_apply_mc /\
           aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\
           aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
           aligned_bytes_loaded s (word 0xb452e8) candidate_poly_key_mc /\
           read SP s = sp /\ read X29 s = word_add sp (word 512) /\ live s /\
           read (memory :> bytes256 key) s = k /\
           read (memory :> bytes128(word 0x2002f0)) s = word 0x6b20657479622d323320646e61707865)
      (\s. read PC s = word(pc+stop) /\
           aead_poly_limbs (word_add sp (word off)) 16 s = poly1305_key_words (snow_key_raw (snow_chacha_initial k nonce)) /\
           aead_poly_limbs (word_add sp (word off)) 36 s =
               (word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32) /\
           aead_poly_pad (word_add sp (word off)) s = snow_poly_pad_words (snow_key_pad (snow_chacha_initial k nonce)))
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X30] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(sp,512);memory :> bytes(word_sub sp (word 96),96);
                  memory :> bytes(word_sub sp (word 272),176);memory :> bytes(word_sub sp (word 112),16)])` in
  let rules = [ALL;ALLPAIRS;SOME_FLAGS;C_ARGUMENTS;SNOW_STREAM_BLOCK_IMAGE;
    SNOW_STREAM_BULK_IMAGE;SNOW_POLY_KEY_IMAGE;AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_RULE `word_sub (word_sub sp (word 96)) (word 176):int64 = word_sub sp (word 272)`;
    WORD_RULE `word_sub (word_sub sp (word 96)) (word 16):int64 = word_sub sp (word 112)`;
    WORD_RULE `word_add (word_sub sp (word 96)) (word 96):int64 = sp`] in
  let norm t = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules t) in
  let st = `word_add sp (word 320):int64` and dst = `word_add sp (word 464):int64` in
  let beginth = INST [n base,`pc:num`] (SPEC_ALL ready) in
  let stream = SPECL [`word_sub sp (word 96):int64`;st;dst;iv;mk_comb(`word:num->int64`,n(base+stop-12))]
     CANDIDATE_SNOW_STREAM_BLOCK_ZERO_WITH_FMOV in
  let finish = INST [mk_comb(`snow_key_raw`,iv),`raw:int128`;mk_comb(`snow_key_pad`,iv),`pad:int128`] (SPEC_ALL init) in
  let apply state th = MP_TAC(norm th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ARM_BIGSTEP_TAC exec state THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(goal,BETA_TAC THEN REWRITE_TAC rules THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN apply "s1" beginth THEN
    MP_TAC(norm (SPECL [st;`k:int256`;`nonce:int64`;`s1:armstate`] SNOW_CHACHA_INITIAL_WORDS)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN apply "s2" stream THEN apply "s3" finish THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;

let CANDIDATE_SNOW_ENCRYPT_KEY_DERIVATION_WITH_FMOV = snow_derive_key false;;
let CANDIDATE_SNOW_DECRYPT_KEY_DERIVATION_WITH_FMOV = snow_derive_key true;;

(* The original function entry receives the Noise cipher key, nonce, 32-byte
   handshake hash and an empty plaintext. Its saved return address is outside
   the key-schedule scratch region. *)
let CANDIDATE_SNOW_ENCRYPT_EMPTY_KEY_WITH_FMOV =
  let pc = `0xb42330` and images = [
    SNOW_MEMCPY_IMAGE;
    AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
    SNOW_STREAM_BLOCK_IMAGE;SNOW_STREAM_BULK_IMAGE;SNOW_POLY_KEY_IMAGE] in
  let rules = [ALLPAIRS;ALL;SOME_FLAGS;C_ARGUMENTS] @ images in
  let apply state th =
    MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules (INST [pc,`pc:num`] (SPEC_ALL th)))) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ARM_BIGSTEP_TAC AEAD_NOISE_ENCRYPT_EXEC state THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  prove
   (`!sp key k nonce ad src dst cap lr. aligned 16 sp /\ chacha20_fmov_contract 0xb44118 /\
      ALLPAIRS nonoverlapping [(word_sub sp (word 272),880)]
        [(word 0xb42330,1040);(word 0xb8d220,188);(word 0xb44cd4,908);(word 0xb44358,872);
         (word 0xb44118,576);(word 0xb452e8,96);(word 0x2002f0,16);(key,32)]
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word 0xb42330) aead_noise_encrypt_mc /\ read PC s = word 0xb42330 /\
            aligned_bytes_loaded s (word 0xb8d220) snow_memcpy_mc /\
            aligned_bytes_loaded s (word 0xb44cd4) aead_stream_apply_mc /\
            aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\
            aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
            aligned_bytes_loaded s (word 0xb452e8) candidate_poly_key_mc /\
            read SP s = word_add sp (word 608) /\ read X30 s = lr /\
            C_ARGUMENTS [key;nonce;ad;word 32;src;word 0;dst;cap] s /\
            read (memory :> bytes256 key) s = k /\
            read (memory :> bytes128(word 0x2002f0)) s = word 0x6b20657479622d323320646e61707865)
       (\s. read PC s = word(0xb42330+536) /\ read SP s = sp /\ read X29 s = word_add sp (word 512) /\
            read X19 s = word 0 /\ read X20 s = dst /\ read X21 s = cap /\ read X22 s = word 32 /\
            read X23 s = ad /\ read X26 s = word_add sp (word 128) /\
            read (memory :> bytes64(word_add sp (word 520))) s = lr /\
            aead_poly_limbs (word_add sp (word 128)) 16 s = poly1305_key_words (snow_key_raw (snow_chacha_initial k nonce)) /\
            aead_poly_limbs (word_add sp (word 128)) 36 s =
               (word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32) /\
            aead_poly_pad (word_add sp (word 128)) s = snow_poly_pad_words (snow_key_pad (snow_chacha_initial k nonce)))
       (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                   X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
        MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(sp,512);memory :> bytes(word_add sp (word 512),96);
                   memory :> bytes(word_sub sp (word 96),96);memory :> bytes(word_sub sp (word 272),176);
                   memory :> bytes(word_sub sp (word 112),16)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN apply "s1" CANDIDATE_SNOW_ENCRYPT_EMPTY_ENTRY THEN
    apply "s2" CANDIDATE_SNOW_ENCRYPT_KEY_DERIVATION_WITH_FMOV THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
