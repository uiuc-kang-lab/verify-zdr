let snow_encrypt_empty_handshake_with finish extra =
  let key = SPECL [`sp:int64`;`key:int64`;`k:int256`;`nonce:int64`;`ad:int64`;`src:int64`;
    `dst:int64`;`cap:int64`;`lr:int64`] CANDIDATE_SNOW_ENCRYPT_EMPTY_KEY in
  let tail = SPECL [`sp:int64`;`ad:int64`;`dst:int64`;`cap:int64`;`snow_key_raw(snow_chacha_initial k nonce)`;
    `snow_key_pad(snow_chacha_initial k nonce)`;`lo:int128`;`hi:int128`;`lr:int64`] finish in
  let rules = [snow_encrypt_return_layout;snow_encrypt_return_code;SOME_FLAGS;ALL;ALLPAIRS;C_ARGUMENTS;
    SNOW_MEMCPY_IMAGE;SNOW_STREAM_BLOCK_IMAGE;SNOW_STREAM_BULK_IMAGE;SNOW_POLY_KEY_IMAGE;
    AEAD_FINAL_CODE_IMAGE `aead_detached_encrypt_mc:byte list` AEAD_DETACHED_ENCRYPT_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC;
    AEAD_FINAL_WRAPPER_IMAGE;AEAD_FINAL_BACKEND_IMAGE;AEAD_PROC_IMAGE;AEAD_POLY_BLOCK_IMAGE] in
  let apply state th = MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ARM_BIGSTEP_TAC AEAD_NOISE_ENCRYPT_EXEC state THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  let original =
  `!sp key k nonce ad src dst cap lo hi lr.
     snow_encrypt_return_layout sp ad dst /\ 16 <= val(cap:int64) /\
     ALLPAIRS nonoverlapping [(word_sub sp (word 272),880)]
       [(word 0xb42330,1040);(word 0xb8d220,188);(word 0xb44cd4,908);(word 0xb44358,872);
        (word 0xb44118,576);(word 0xb452e8,96);(word 0x2002f0,16);(key,32)]
     ==> ensures arm
      (\s. snow_encrypt_return_code s /\ read PC s = word 0xb42330 /\
           aligned_bytes_loaded s (word 0xb8d220) snow_memcpy_mc /\
           aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
           aligned_bytes_loaded s (word 0xb452e8) candidate_poly_key_mc /\
           read SP s = word_add sp (word 608) /\ read X30 s = lr /\
           C_ARGUMENTS [key;nonce;ad;word 32;src;word 0;dst;cap] s /\
           read (memory :> bytes256 key) s = k /\
           read (memory :> bytes128(word 0x2002f0)) s = word 0x6b20657479622d323320646e61707865 /\
           read (memory :> bytes128 ad) s = lo /\ read (memory :> bytes128(word_add ad (word 16))) s = hi)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 608) /\ read X0 s = word 16 /\
           read (memory :> bytes128 dst) s = snow_handshake_tag k nonce lo hi)
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                  X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
       MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(sp,512);memory :> bytes(word_add sp (word 512),96);
                  memory :> bytes(word_sub sp (word 96),96);memory :> bytes(word_sub sp (word 272),176);
                  memory :> bytes(word_sub sp (word 112),16);memory :> bytes(word_sub sp (word 432),432);
                  memory :> bytes(dst,16)])` in
  let goal = match extra with None -> original | Some p ->
    let vars,imp = strip_forall original in
    let guard,stmt = dest_imp imp in
    let head,args = strip_comb stmt in
    match args with [arm;pre;post;frame] ->
      let st,returned = dest_abs post in
      list_mk_forall(vars,mk_imp(guard,list_mk_comb(head,[arm;pre;
        mk_abs(st,mk_conj(returned,vsubst[st,`s:armstate`] p));frame])))
    | _ -> failwith "expected Snow encrypt triple" in
  prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN apply "s1" key THEN apply "s2" tail THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[snow_handshake_tag]);;

let CANDIDATE_SNOW_ENCRYPT_EMPTY_HANDSHAKE =
  snow_encrypt_empty_handshake_with CANDIDATE_SNOW_ENCRYPT_POST_KEY_RETURN None;;

let CANDIDATE_SNOW_ENCRYPT_EMPTY_HANDSHAKE_RFC8439 =
  let native = SPEC_ALL CANDIDATE_SNOW_ENCRYPT_EMPTY_HANDSHAKE in
  let goal = concl native in
  let eq = find_term (fun t -> is_eq t && fst(strip_comb(rhs t)) = `snow_handshake_tag`) goal in
  let same = (GEN_REWRITE_CONV I [GSYM VAL_EQ] THENC REWRITE_CONV[SNOW_HANDSHAKE_TAG_RFC8439]) eq in
  GEN_ALL(REWRITE_RULE[same] native);;
