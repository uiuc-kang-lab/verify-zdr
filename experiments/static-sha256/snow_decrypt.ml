(* Trace the 16-byte Snow ciphertext from the public eight-argument entry
   through ChaCha block zero, Poly1305 initialization, the detached tag check,
   and both public Rust Result encodings. *)
let snow_empty_decrypt key_derivation =
  let sp = `word_add stack (word 448):int64` and pc = `0xb41eac` in
  let iv = `snow_chacha_initial k nonce` in
  let raw = mk_comb(`snow_key_raw`,iv) and pad = mk_comb(`snow_key_pad`,iv) in
  let tuple = mk_comb(`snow_poly_pad_words`,pad) in
  let words = striplist dest_pair (rhs(concl(SPEC pad snow_poly_pad_words))) in
  let status = list_mk_comb(`snow_decrypt_valid`,[raw;tuple;`lo:int128`;`hi:int128`;`expected:int128`]) in
  let entry = SPECL [pc;sp;`key:int64`;`nonce:int64`;`ad:int64`;`cipher:int64`;`dst:int64`;`cap:int64`;`result:int64`;`lr:int64`]
                    CANDIDATE_SNOW_DECRYPT_EMPTY_ENTRY in
  let derive = INST [sp,`sp:int64`] (SPEC_ALL key_derivation) in
  let tail = INST ([raw,`raw:int128`;`val(cap:int64)`,`n:num`] @
                   zip words [`p:int32`;`q:int32`;`u:int32`;`t:int32`]) (SPEC_ALL CANDIDATE_SNOW_DECRYPT_FRESH_KEY_RETURN) in
  let tail = REWRITE_RULE[GSYM(SPEC pad snow_poly_pad_words)] tail in
  let post = snow_decrypt_post `stack:int64` `result:int64` `dst:int64` `val(cap:int64)` `before:num` `lr:int64` status in
  let armframe = `MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                    X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(stack,1056);memory :> bytes(result,16)]` in
  let rules = [ALLPAIRS;ALL;SOME_FLAGS;C_ARGUMENTS;snow_decrypt_layout;snow_decrypt_images;SNOW_MEMCPY_IMAGE;SNOW_POLY_KEY_IMAGE;
    SNOW_STREAM_BLOCK_IMAGE;AEAD_STREAM_BULK_IMAGE;AEAD_FINAL_WRAPPER_IMAGE;AEAD_FINAL_BACKEND_IMAGE;AEAD_PROC_IMAGE;AEAD_POLY_BLOCK_IMAGE;
    AEAD_COMPARE_BYTE_IMAGE;AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_detached_decrypt_mc:byte list` AEAD_DETACHED_DECRYPT_EXEC;
    WORD_RULE `word_sub (word_add stack (word 448)) (word 272):int64=word_add stack (word 176)`;
    WORD_RULE `word_sub (word_add stack (word 448)) (word 96):int64=word_add stack (word 352)`;
    WORD_RULE `word_sub (word_add stack (word 448)) (word 112):int64=word_add stack (word 336)`;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let apply name th = MP_TAC(CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ARM_BIGSTEP_TAC AEAD_NOISE_DECRYPT_EXEC name THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  let native = vsubst [post,`post:armstate->bool`;armframe,`frame:armstate->armstate->bool`]
  `snow_decrypt_layout stack ad cipher dst (val cap) result /\
    ALLPAIRS nonoverlapping [(stack,1056)]
       [(key,32);(word 0xb44118,576);(word 0xb452e8,96);(word 0xb8d220,188);(word 0x2002f0,16)]
    ==> ensures arm
       (\s. snow_decrypt_images s /\ read PC s = word 0xb41eac /\
            aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
            aligned_bytes_loaded s (word 0xb452e8) candidate_poly_key_mc /\ aligned_bytes_loaded s (word 0xb8d220) snow_memcpy_mc /\
            read SP s = word_add stack (word 1056) /\ C_ARGUMENTS [key;nonce;ad;word 32;cipher;word 16;dst;cap] s /\
            read X8 s = result /\ read X30 s = lr /\ read (memory :> bytes256 key) s = k /\
            read (memory :> bytes128(word 0x2002f0)) s = word 0x6b20657479622d323320646e61707865 /\
            read (memory :> bytes128 ad) s = lo /\ read (memory :> bytes128(word_add ad (word 16))) s = hi /\
            read (memory :> bytes128 cipher) s = expected /\ read (memory :> bytes(dst,val cap)) s = before)
       post frame` in
  let premise,body = dest_imp native in
  let transfer = `chacha20_fmov_contract 0xb44118` in
  let g = if can (find_term ((=) transfer)) (concl derive) then mk_imp(mk_conj(premise,transfer),body) else native in
  GEN_ALL(prove(g,REWRITE_TAC rules THEN BETA_TAC THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN apply "s1" entry THEN apply "s2" derive THEN apply "s3" tail THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;

let SNOW_DECRYPT_DERIVED_TAG = prove
 (`!k nonce lo hi expected.
     snow_decrypt_valid (snow_key_raw (snow_chacha_initial k nonce)) (snow_poly_pad_words (snow_key_pad (snow_chacha_initial k nonce)))
                        lo hi expected <=>
     (poly1305_reference (val(poly1305_r (snow_key_raw (snow_chacha_initial k nonce))))
         [lo;hi;word_join (word 0:int64) (word 32:int64)] 0 + val(snow_key_pad (snow_chacha_initial k nonce)))
       MOD 2 EXP 128 = val(expected:int128)`,
  let pack = prove(`!pad. poly1305_pack(snow_poly_pad_words pad) = pad`,
    REWRITE_TAC[snow_poly_pad_words;poly1305_pack] THEN CONV_TAC WORD_BLAST) in
  REWRITE_TAC[snow_decrypt_valid;pack]);;

let CANDIDATE_SNOW_DECRYPT_EMPTY = REWRITE_RULE[SNOW_DECRYPT_DERIVED_TAG]
  (snow_empty_decrypt CANDIDATE_SNOW_DECRYPT_KEY_DERIVATION);;

(* Writer and reader use the same derived handshake tag. *)
let CANDIDATE_SNOW_DECRYPT_MATCH = REWRITE_RULE[GSYM SNOW_HANDSHAKE_TAG_RFC8439;VAL_EQ]
  CANDIDATE_SNOW_DECRYPT_EMPTY;;
