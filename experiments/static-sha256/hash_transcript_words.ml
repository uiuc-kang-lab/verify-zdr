(* Noise's mixHash input consists of the current transcript digest followed
   by the 16 authentication bytes, both in their in-memory wire order. *)
let noise_handshake_transcript_hash = new_definition
 `noise_handshake_transcript_hash (ad:int256) (tag:int128):int256 =
    word(sha256_digest_num(sha256_message_state sha256_standard_iv
          (APPEND (bytelist_of_num 32 (val ad)) (bytelist_of_num 16 (val tag)))))`;;

let HASH_TRANSCRIPT_READ_WORDS = prove
 (`(!p s. read (memory :> bytes(p,32)) (s:armstate) = val(read (memory :> bytes256 p) s)) /\
   (!p s. read (memory :> bytes(p,16)) (s:armstate) = val(read (memory :> bytes128 p) s))`,
  REWRITE_TAC[BYTES256_WBYTES;BYTES128_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_128;DIMINDEX_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CANDIDATE_HASH_32_16_WORDS =
  let bound = prove
   (`!x. sha256_digest_num x < 2 EXP 256`,
    REWRITE_TAC[FORALL_PAIR_THM;sha256_digest_num;VAL_BOUND_256]) in
  let value = prove
   (`!p s x. read (memory :> bytes(p,32)) (s:armstate) = sha256_digest_num x <=>
            read (memory :> bytes256 p) s = word(sha256_digest_num x)`,
    REWRITE_TAC[HASH_TRANSCRIPT_READ_WORDS;GSYM VAL_EQ;VAL_WORD;DIMINDEX_256] THEN SIMP_TAC[MOD_LT;bound]) in
  let h = INST [`bytelist_of_num 32 (val(ad:int256))`,`lmsg:byte list`;
                `bytelist_of_num 16 (val(tag:int128))`,`rmsg:byte list`]
    (SPEC_ALL CANDIDATE_HASH_32_16_MESSAGE) in
  GEN_ALL(SIMP_RULE[value;candidate_hash_short_domain;LENGTH_BYTELIST_OF_NUM;NUM_OF_BYTELIST_OF_NUM;
    ARITH_RULE `256 EXP 32 = 2 EXP 256`;ARITH_RULE `256 EXP 16 = 2 EXP 128`;
    VAL_BOUND_256;VAL_BOUND_128;MOD_LT;HASH_TRANSCRIPT_READ_WORDS;VAL_EQ;GSYM noise_handshake_transcript_hash] h);;
