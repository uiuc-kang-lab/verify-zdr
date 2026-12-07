(* Noise fixes the HMAC key at 32 bytes. Pad and digest numbers use the
   little-endian memory interpretation, with the first wire byte at bit zero. *)
let noise_hmac_sha256 = new_definition
 `noise_hmac_sha256 (key:int256) (msg:byte list) =
    let inner = sha256_digest_num (sha256_message_state sha256_standard_iv
      (APPEND (bytelist_of_num 64 (candidate_hmac_pad key (word 0x36))) msg)) in
    sha256_digest_num (sha256_message_state sha256_standard_iv
      (APPEND (bytelist_of_num 64 (candidate_hmac_pad key (word 0x5c)))
              (bytelist_of_num 32 inner)))`;;

let SHA256_DIGEST_NUM_BOUND = prove
 (`!v. sha256_digest_num v < 2 EXP 256`,
  REWRITE_TAC[FORALL_PAIR_THM;sha256_digest_num;GSYM DIMINDEX_256] THEN
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC VAL_BOUND);;

let NOISE_HMAC_SHA256_BOUND = prove
 (`!key msg. noise_hmac_sha256 key msg < 2 EXP 256`,
  REWRITE_TAC[noise_hmac_sha256;LET_DEF;LET_END_DEF;SHA256_DIGEST_NUM_BOUND]);;

(* Evaluate one concrete SHA-256 message with a 64-byte HMAC pad and a
   suffix shorter than 56 bytes. Both blocks go through all 64 FIPS rounds. *)
let hmac_reference_hash_conv =
  let one = CONV_RULE (LAND_CONV (RAND_CONV NUM_SUC_CONV))
                      (INST [`0`,`i:num`] (CONJUNCT2 sha256_chain)) in
  let eval = DEPTH_CONV (FIRST_CONV
    [EL_CONV;WORD_RED_CONV;NUM_RED_CONV;BETA_CONV;
     CHANGED_CONV (PURE_REWRITE_CONV [COND_CLAUSES])]) in
  let reduce_block tm =
    match strip_comb tm with
    | fn,[_;_;n] when fn = `sha256_chain` && n = `1` ->
        (REWRITE_CONV [one;CONJUNCT1 sha256_chain;sha256_standard_iv;MAP;sha256_words] THENC
         DEPTH_CONV EL_CONV THENC SHA256_COMPRESS_CONV [sha256_words;sha256_block_words]) tm
    | _ -> failwith "reduce_block" in
  fun tm ->
    let head,msg = dest_comb tm in
    if head <> `sha256_message_state sha256_standard_iv` then failwith "hmac_reference_hash_conv";
    let prefix,tail = dest_binop `APPEND:byte list->byte list->byte list` msg in
    let rule = SPECL [`sha256_standard_iv`;prefix;tail;`1`] SHA256_MESSAGE_PADDED_RESULT in
    let rule = CONV_RULE (LAND_CONV (REWRITE_CONV [LENGTH_BYTELIST_OF_NUM;LENGTH;LENGTH_REPLICATE;LENGTH_APPEND] THENC eval)) rule in
    let rule = REWRITE_RULE [IMP_CLAUSES] rule in
    CONV_RULE (RAND_CONV (REWRITE_CONV [sha256_padded_result;LENGTH_BYTELIST_OF_NUM;LENGTH;LENGTH_REPLICATE;LENGTH_APPEND;
      SHA256_BYTELIST_APPEND;NUM_OF_BYTELIST_OF_NUM;num_of_bytelist;candidate_hmac_pad] THENC eval THENC DEPTH_CONV reduce_block)) rule;;

let HMAC_REFERENCE_VECTOR_TAC =
  let digest tm =
    if not(is_comb tm && rator tm = `sha256_digest_num`) then failwith "digest";
    (RAND_CONV hmac_reference_hash_conv THENC
     REWRITE_CONV [sha256_digest_num;sha256_pack4] THENC WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) tm in
  REWRITE_TAC[noise_hmac_sha256;LET_DEF;LET_END_DEF;MAP] THEN
  CONV_TAC (DEPTH_CONV digest THENC WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN REFL_TAC;;

(* RFC 4231 section 4.2. Extending its twenty 0x0b key bytes by twelve zero
   bytes gives the same 64-byte HMAC block key under the Noise key profile. *)
let NOISE_HMAC_SHA256_RFC4231_1 = prove
 (`noise_hmac_sha256 (word 0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b)
       (MAP (word:num->byte) [72;105;32;84;104;101;114;101]) =
    val(word_bytereverse(word 0xb0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7:int256))`,
  HMAC_REFERENCE_VECTOR_TAC);;

(* Noise uses empty HKDF info and exactly two 32-byte output blocks. *)
let noise_hkdf_sha256 = new_definition
 `noise_hkdf_sha256 key input =
    let prk:int256 = word(noise_hmac_sha256 key input) in
    let first = noise_hmac_sha256 prk [word 1] in
    (first,noise_hmac_sha256 prk (APPEND (bytelist_of_num 32 first) [word 2]))`;;

(* RFC 5869 appendix A.3 uses empty salt and info. Empty salt yields the same
   SHA-256 block key as the all-zero 32-byte Noise chaining key. The RFC
   publishes 42 bytes, covering the entire first block and ten of the second. *)
let NOISE_HKDF_SHA256_RFC5869_A3 =
  let instantiate = vsubst
   [`bytelist_of_num 22 0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b`,`ikm:byte list`;
    `word_bytereverse(word 0x19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04:int256)`,`prk:int256`;
    `word_bytereverse(word 0x8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d:int256)`,`t1:int256`;
    `val(word_bytereverse(word 0x9d201395faa4b61a96c8:80 word))`,`truncated:num`] in
  let extract = prove(instantiate `noise_hmac_sha256 (word 0) ikm = val(prk:int256)`,HMAC_REFERENCE_VECTOR_TAC)
  and expand1 = prove(instantiate `noise_hmac_sha256 prk [word 1] = val(t1:int256)`,HMAC_REFERENCE_VECTOR_TAC)
  and expand2 = prove(instantiate
    `noise_hmac_sha256 prk (APPEND (bytelist_of_num 32 (val(t1:int256))) [word 2]) MOD (256 EXP 10) = truncated`,
    HMAC_REFERENCE_VECTOR_TAC) in
  prove(instantiate
    `noise_hmac_sha256 (word 0) ikm = val(prk:int256) /\
     FST(noise_hkdf_sha256 (word 0) ikm) = val(t1:int256) /\
     SND(noise_hkdf_sha256 (word 0) ikm) MOD (256 EXP 10) = truncated`,
    REWRITE_TAC[noise_hkdf_sha256;LET_DEF;LET_END_DEF;extract;WORD_VAL;expand1;expand2;FST;SND]);;
