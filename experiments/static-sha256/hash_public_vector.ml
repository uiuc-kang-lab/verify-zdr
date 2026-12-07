(* The two in-memory words contain the consecutive bytes 00 through 3f.
   Both compression blocks, including the fresh padding block, are evaluated. *)
let HASH_PUBLIC_PAIR_00_3F =
  let one = CONV_RULE (LAND_CONV (RAND_CONV NUM_SUC_CONV))
            (INST [`0`,`i:num`] (CONJUNCT2 sha256_chain)) in
  let two = CONV_RULE (LAND_CONV (RAND_CONV NUM_SUC_CONV))
            (INST [`1`,`i:num`] (CONJUNCT2 sha256_chain)) in
  prove
   (`noise_handshake_public_hash (word 0x1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100) (word 0x3f3e3d3c3b3a393837363534333231302f2e2d2c2b2a29282726252423222120) =
     word_bytereverse(word 0xfdeab9acf3710362bd2658cdc9a29e8f9c757fcf9811603a8c447cd1d9151108:int256)`,
    REWRITE_TAC[noise_handshake_public_hash;sha256_message_state;LET_DEF;LET_END_DEF;sha256_padding;
      SHA256_BYTELIST_APPEND;LENGTH;LENGTH_APPEND;LENGTH_REPLICATE;LENGTH_BYTELIST_OF_NUM;LENGTH_REVERSE;
      NUM_OF_BYTELIST_OF_NUM;num_of_bytelist;SHA256_ZERO_REPLICATE;SHA256_LENGTH_ENDIAN] THEN
    CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    REWRITE_TAC[COND_CLAUSES;one;two;CONJUNCT1 sha256_chain;sha256_standard_iv] THEN
    CONV_TAC (DEPTH_CONV EL_CONV THENC
      DEPTH_CONV (SHA256_COMPRESS_CONV [sha256_words;sha256_block_words]) THENC
      REWRITE_CONV[sha256_digest_num;sha256_pack4] THENC WORD_REDUCE_CONV THENC NUM_REDUCE_CONV)
    THEN REFL_TAC);;

let CANDIDATE_HASH_32_32_VECTOR =
  let prior = rand(rator(lhs(concl HASH_PUBLIC_PAIR_00_3F)))
  and peer = rand(lhs(concl HASH_PUBLIC_PAIR_00_3F)) in
  GEN_ALL(REWRITE_RULE[HASH_PUBLIC_PAIR_00_3F]
    (INST [prior,`prior:int256`;peer,`peer:int256`] (SPEC_ALL CANDIDATE_HASH_32_32_WORDS)));;
