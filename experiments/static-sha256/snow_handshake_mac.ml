(* Empty Noise handshake payloads authenticate the 32-byte handshake hash.
   All ChaCha and Poly1305 state in the tag comes from the caller's key and
   unsigned little-endian sequence number. *)
let snow_handshake_tag = new_definition
 `snow_handshake_tag key nonce lo hi =
    aead_noise_empty_tag (poly1305_key_words(snow_key_raw(snow_chacha_initial key nonce)))
      (word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32)
      lo hi (snow_poly_pad_words(snow_key_pad(snow_chacha_initial key nonce)))`;;

let SNOW_HANDSHAKE_TAG_RFC8439 = prove
 (`!key nonce lo hi. val(snow_handshake_tag key nonce lo hi) =
      (poly1305_reference (val(poly1305_r(snow_key_raw(snow_chacha_initial key nonce))))
         [lo;hi;word_join (word 0:int64) (word 32:int64)] 0 +
       val(snow_key_pad(snow_chacha_initial key nonce))) MOD 2 EXP 128`,
  let zero = `(word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32)` in
  let empty = prove(vsubst [zero,`h:int32#int32#int32#int32#int32`]
    `poly1305_h_bound(poly1305_limbvals h) /\ poly1305_num(poly1305_limbvals h) MOD (2 EXP 130 - 5) = 0`,
    REWRITE_TAC[poly1305_h_bound;poly1305_limbvals;poly1305_num;VAL_WORD_0] THEN CONV_TAC NUM_REDUCE_CONV) in
  let pad = prove(`!x:int128. poly1305_pack(snow_poly_pad_words x) = x`,
                  REWRITE_TAC[snow_poly_pad_words;poly1305_pack] THEN CONV_TAC WORD_BLAST) in
  REPEAT GEN_TAC THEN REWRITE_TAC[snow_handshake_tag;aead_noise_empty_tag] THEN
  SIMP_TAC[NOISE_AEAD_TAG_VALUE;POLY1305_KEY_WORDS_VALUE;empty;pad]);;
