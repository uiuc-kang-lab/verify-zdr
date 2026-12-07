(* Streaming composition for the FIPS reference used by the linked block
   theorem. Input numbers encode the bytes at increasing addresses, least
   significant byte first; compression performs its own big-endian reads. *)
let SHA256_CHAIN_INITIAL_WORDS = prove
 (`!state input. sha256_chain (sha256_words state) input 0 = state`,
  REWRITE_TAC[FORALL_PAIR_THM;CONJUNCT1 sha256_chain;sha256_words] THEN
  REPEAT GEN_TAC THEN CONV_TAC (DEPTH_CONV EL_CONV) THEN REFL_TAC);;

let SHA256_BLOCK_WORDS_SHIFT = prove
 (`!x a b. sha256_block_words (x DIV 2 EXP (512*a)) b = sha256_block_words x (a+b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM;sha256_block_words;DIV_DIV;GSYM EXP_ADD;
    ARITH_RULE `512*a + 8*(64*b + 4*j) = 8*(64*(a+b) + 4*j)`]);;

let SHA256_CHAIN_SPLIT = prove
 (`!iv x a b. sha256_chain iv x (a+b) =
     sha256_chain (sha256_words (sha256_chain iv x a)) (x DIV 2 EXP (512*a)) b`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;SHA256_CHAIN_INITIAL_WORDS;CONJUNCT2 sha256_chain;
                  SHA256_BLOCK_WORDS_SHIFT]);;

let SHA256_COMPRESS_WORDS_EXT = prove
 (`!iv f g. (!j. j < 16 ==> f j = g j) ==> sha256_compress_block iv f = sha256_compress_block iv g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!t. sha256_w f t = sha256_w g t` ASSUME_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (BINOP_CONV) [sha256_w] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `~(t<16) ==> t-2<t /\ t-7<t /\ t-15<t /\ t-16<t`];
    REWRITE_TAC[sha256_compress_block] THEN AP_TERM_TAC THEN
    SPEC_TAC(`64`,`t:num`) THEN INDUCT_TAC THEN ASM_REWRITE_TAC[sha256_work]]);;

let SHA256_CHAIN_LOW_BYTES = prove
 (`!iv x k m. m <= k ==> sha256_chain iv (x MOD 2 EXP (512*k)) m = sha256_chain iv x m`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[sha256_chain] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `SUC m <= k ==> m <= k`] THEN
  MATCH_MP_TAC SHA256_COMPRESS_WORDS_EXT THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[sha256_block_words;DIV_MOD;GSYM EXP_ADD;MOD_MOD_EXP_MIN] THEN
  ASM_SIMP_TAC[ARITH_RULE `SUC m <= k /\ j < 16 ==> MIN (512*k) (8*(64*m+4*j)+8*4) =
                                                    8*(64*m+4*j)+8*4`]);;

let SHA256_BYTELIST_APPEND = prove
 (`!prefix suffix. num_of_bytelist(APPEND prefix suffix) =
    num_of_bytelist prefix + 256 EXP (LENGTH prefix) * num_of_bytelist suffix`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;num_of_bytelist;LENGTH;EXP] THEN ARITH_TAC);;

let SHA256_BLOCK_RADIX = prove
 (`!k. 256 EXP (64*k) = 2 EXP (512*k)`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ARITH_RULE `256 = 2 EXP 8`] THEN
  REWRITE_TAC[GSYM EXP_MULT;ARITH_RULE `8*(64*k)=512*k`]);;

let SHA256_CHAIN_APPEND = prove
 (`!iv prefix suffix k n. LENGTH prefix = 64*k ==>
    sha256_chain iv (num_of_bytelist(APPEND prefix suffix)) (k+n) =
    sha256_chain (sha256_words (sha256_chain iv (num_of_bytelist prefix) k))
                 (num_of_bytelist suffix) n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `num_of_bytelist prefix < 2 EXP (512*k)` ASSUME_TAC THENL
   [MP_TAC(SPEC `prefix:byte list` NUM_OF_BYTELIST_BOUND) THEN
    ASM_REWRITE_TAC[SHA256_BLOCK_RADIX];ALL_TAC] THEN
  MP_TAC(SPECL [`iv:num->int32`;`num_of_bytelist(APPEND prefix suffix)`;`k:num`;`k:num`]
                SHA256_CHAIN_LOW_BYTES) THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SHA256_CHAIN_SPLIT] THEN
  ASM_SIMP_TAC[LE_REFL;SHA256_BYTELIST_APPEND;SHA256_BLOCK_RADIX;MOD_MULT_ADD;DIV_MULT_ADD;MOD_LT;DIV_LT;EXP_EQ_0;ADD_CLAUSES;ARITH] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let SHA256_STREAM_PREFIX = prove
 (`!iv prefix tail k. LENGTH prefix = 64*k ==>
     sha256_chain iv (num_of_bytelist(APPEND prefix tail)) k =
     sha256_chain iv (num_of_bytelist prefix) k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`iv:num->int32`;`prefix:byte list`;`tail:byte list`;`k:num`;`0`]
               SHA256_CHAIN_APPEND) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;SHA256_CHAIN_INITIAL_WORDS]);;

let SHA256_STREAM_PARTS = prove
 (`!prefix tail k. LENGTH prefix = 64*k /\ LENGTH tail < 64 ==>
    LENGTH(APPEND prefix tail) DIV 64 = k /\ LENGTH(APPEND prefix tail) MOD 64 = LENGTH tail /\
    num_of_bytelist(APPEND prefix tail) DIV 2 EXP (512*k) = num_of_bytelist tail`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `prefix:byte list` NUM_OF_BYTELIST_BOUND) THEN
  ASM_REWRITE_TAC[SHA256_BLOCK_RADIX] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LENGTH_APPEND;SHA256_BYTELIST_APPEND;SHA256_BLOCK_RADIX;DIV_MULT_ADD;
               MOD_MULT_ADD;DIV_LT;MOD_LT;EXP_EQ_0;ADD_CLAUSES;ARITH]);;

(* A new update can complete blocks starting in the old buffered suffix.
   The division and remainder specify exactly what to compress and retain. *)
let SHA256_STREAM_UPDATE = prove
 (`!iv prefix pending chunk whole tail k q.
    LENGTH prefix = 64*k /\ LENGTH pending < 64 /\
    APPEND pending chunk = APPEND whole tail /\ LENGTH whole = 64*q /\ LENGTH tail < 64
    ==> let msg = APPEND (APPEND prefix pending) chunk in
        sha256_chain iv (num_of_bytelist msg) (LENGTH msg DIV 64) =
          sha256_chain (sha256_words (sha256_chain iv (num_of_bytelist prefix) k))
                       (num_of_bytelist whole) q /\
        LENGTH msg MOD 64 = LENGTH tail /\
        num_of_bytelist msg DIV 2 EXP (512*(k+q)) = num_of_bytelist tail`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  SUBGOAL_THEN `APPEND (APPEND prefix pending) chunk = APPEND (APPEND prefix whole) tail:byte list`
   SUBST1_TAC THENL [ASM_REWRITE_TAC[GSYM APPEND_ASSOC];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(APPEND prefix whole:byte list) = 64*(k+q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND;LEFT_ADD_DISTRIB];ALL_TAC] THEN
  MP_TAC(SPECL [`APPEND prefix whole:byte list`;`tail:byte list`;`k+q:num`] SHA256_STREAM_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[SHA256_STREAM_PREFIX;SHA256_CHAIN_APPEND]);;

let sha256_padding = new_definition
 `sha256_padding n =
   CONS (word 128:byte) (APPEND (REPLICATE (if n MOD 64 < 56 then 55 - n MOD 64 else 119 - n MOD 64) (word 0))
                               (REVERSE (bytelist_of_num 8 (8*n))))`;;

let sha256_message_state = new_definition
 `sha256_message_state iv msg =
   let padded = APPEND msg (sha256_padding (LENGTH msg)) in
   sha256_chain iv (num_of_bytelist padded) (LENGTH padded DIV 64)`;;

let SHA256_PADDING_LENGTH = prove
 (`!n. n + LENGTH(sha256_padding n) =
        64 * (n DIV 64 + (if n MOD 64 < 56 then 1 else 2))`,
  GEN_TAC THEN REWRITE_TAC[sha256_padding;LENGTH;LENGTH_APPEND;LENGTH_REPLICATE;LENGTH_REVERSE;
                           LENGTH_BYTELIST_OF_NUM] THEN
  MP_TAC(SPECL [`n:num`;`64`] DIVISION) THEN REWRITE_TAC[ARITH] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let SHA256_FINAL_FROM_PREFIX = prove
 (`!iv prefix tail k. LENGTH prefix = 64*k /\ LENGTH tail < 64 ==>
    sha256_message_state iv (APPEND prefix tail) =
    sha256_chain (sha256_words (sha256_chain iv (num_of_bytelist prefix) k))
      (num_of_bytelist (APPEND tail (sha256_padding (64*k + LENGTH tail))))
      (if LENGTH tail < 56 then 1 else 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sha256_message_state;LET_DEF;LET_END_DEF] THEN
  REWRITE_TAC[LENGTH_APPEND;SHA256_PADDING_LENGTH] THEN
  ASM_SIMP_TAC[DIV_MULT;DIV_MULT_ADD;MOD_MULT_ADD;DIV_LT;MOD_LT;ARITH;ADD_CLAUSES;
               GSYM APPEND_ASSOC;SHA256_CHAIN_APPEND]);;

(* Relate the eight FIPS length octets to the uint64 reversed by the native
   finalizer. The joins are little-endian, matching the memory component. *)
let SHA256_NUM_OCTETS = prove
 (`!a b c d e f g h:byte. num_of_bytelist [a;b;c;d;e;f;g;h] =
   val(word_join
       (word_join (word_join h g:int16) (word_join f e:int16):int32)
       (word_join (word_join d c:int16) (word_join b a:int16):int32):int64)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_of_bytelist] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE;DIMINDEX_8;DIMINDEX_16;DIMINDEX_32;DIMINDEX_64;ARITH] THEN
  CONV_TAC NUM_RING);;

let SHA256_LENGTH_ENDIAN = prove
 (`!n. num_of_bytelist (REVERSE (bytelist_of_num 8 n)) = val(word_bytereverse(word n:int64))`,
  let eight = prove
   (`!l:byte list. LENGTH l = 8 ==> num_of_bytelist(REVERSE l) =
      val(word_bytereverse(word(num_of_bytelist l):int64))`,
    GEN_TAC THEN REWRITE_TAC[ARITH_RULE `8 = SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC 0)))))))`;
                         LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REVERSE;APPEND;SHA256_NUM_OCTETS;WORD_VAL] THEN
    AP_TERM_TAC THEN CONV_TAC BITBLAST_RULE) in
  GEN_TAC THEN MP_TAC(ISPEC `bytelist_of_num 8 n` eight) THEN
  REWRITE_TAC[LENGTH_BYTELIST_OF_NUM;NUM_OF_BYTELIST_OF_NUM] THEN
  REWRITE_TAC[ARITH_RULE `256 EXP 8 = 2 EXP 64`;GSYM DIMINDEX_64;WORD_MOD_SIZE]);;

let SHA256_ZERO_REPLICATE = prove
 (`!k. num_of_bytelist(REPLICATE k (word 0)) = 0`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE;num_of_bytelist;VAL_WORD_0;ARITH]);;

let SHA256_PADDED_TAIL = prove
 (`!tail blocks. LENGTH tail < 64 ==>
    num_of_bytelist(APPEND tail (sha256_padding (64*blocks+LENGTH tail))) =
    num_of_bytelist tail + 128 * 2 EXP (8*LENGTH tail) +
    (if LENGTH tail < 56 then 2 EXP 448 else 2 EXP 960) *
    val(word_bytereverse(word(8*(64*blocks+LENGTH tail)):int64))`,
  let radix = prove
   (`!a b. 256 EXP a * (256 * (256 EXP b * x)) = 2 EXP (8*(a+1+b)) * x`,
    REPEAT GEN_TAC THEN REWRITE_TAC[MULT_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXP_MULT;ARITH_RULE `2 EXP 8 = 256`;EXP_ADD;EXP_1;MULT_ASSOC]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[sha256_padding;SHA256_BYTELIST_APPEND;num_of_bytelist;
    LENGTH_REPLICATE;SHA256_ZERO_REPLICATE;SHA256_LENGTH_ENDIAN;VAL_WORD;DIMINDEX_8;ARITH;
    ADD_CLAUSES;LEFT_ADD_DISTRIB;radix] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD;MOD_LT;ARITH] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `p < 56 ==> 8*(p+1+(55-p)) = 448`;
    ARITH_RULE `p < 64 ==> 8*(p+1+(119-p)) = 960`;
    EXP_MULT;ARITH_RULE `2 EXP 8 = 256`;ADD_ASSOC;MULT_SYM] THEN
  ASM_SIMP_TAC[ARITH_RULE `p < 56 ==> (p*8+8)+(55-p)*8 = 448`;
               ARITH_RULE `p < 64 ==> (p*8+8)+(119-p)*8 = 960`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;

let sha256_padded_result = new_definition
 `sha256_padded_result iv p marked (len:int64) =
    if p < 56 then sha256_chain iv (marked + 2 EXP 448 * val len) 1
    else sha256_chain (sha256_words (sha256_chain iv marked 1)) (2 EXP 448 * val len) 1`;;

let SHA256_CHAIN_TWO_WORDS = prove
 (`!iv lo hi. lo < 2 EXP 512 ==>
    sha256_chain iv (lo + 2 EXP 512 * hi) 2 =
    sha256_chain (sha256_words (sha256_chain iv lo 1)) hi 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`iv:num->int32`;`lo + 2 EXP 512 * hi`;`1`;`1`] SHA256_CHAIN_LOW_BYTES) THEN
  MP_TAC(SPECL [`iv:num->int32`;`lo + 2 EXP 512 * hi`;`1`;`1`] SHA256_CHAIN_SPLIT) THEN
  ASM_SIMP_TAC[ARITH_RULE `1+1=2`;MULT_CLAUSES;LE_REFL;MOD_MULT_ADD;DIV_MULT_ADD;
               EXP_EQ_0;ARITH_EQ;MOD_LT;DIV_LT;ADD_CLAUSES] THEN MESON_TAC[]);;

let SHA256_BYTE_RADIX = prove
 (`!n. 256 EXP n = 2 EXP (8*n)`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ARITH_RULE `256 = 2 EXP 8`] THEN
  REWRITE_TAC[GSYM EXP_MULT]);;

let SHA256_MARKED_BOUND = prove
 (`!tail:byte list. LENGTH tail < 64 ==>
    num_of_bytelist tail + 128 * 2 EXP (8*LENGTH tail) < 2 EXP 512`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `APPEND tail [word 128]:byte list` NUM_OF_BYTELIST_BOUND) THEN
  REWRITE_TAC[SHA256_BYTELIST_APPEND;num_of_bytelist;LENGTH_APPEND;LENGTH;VAL_WORD;
    DIMINDEX_8;ARITH_RULE `128 MOD 2 EXP 8 = 128`; ARITH_RULE `SUC 0 = 1`;
    ADD_CLAUSES;MULT_CLAUSES] THEN
  REWRITE_TAC[SHA256_BYTE_RADIX] THEN
  MATCH_MP_TAC (ARITH_RULE `a=b /\ c<=d ==> a<c ==> b<d`) THEN CONJ_TAC THENL
   [ARITH_TAC;REWRITE_TAC[LE_EXP;ARITH] THEN ASM_ARITH_TAC]);;

let SHA256_MESSAGE_PADDED_RESULT = prove
 (`!iv prefix tail k. LENGTH prefix = 64*k /\ LENGTH tail < 64 ==>
    sha256_message_state iv (APPEND prefix tail) =
    sha256_padded_result (sha256_words (sha256_chain iv (num_of_bytelist prefix) k))
      (LENGTH tail) (num_of_bytelist tail + 128 * 2 EXP (8*LENGTH tail))
      (word_bytereverse(word(8*(64*k+LENGTH tail))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SHA256_FINAL_FROM_PREFIX; SHA256_PADDED_TAIL;sha256_padded_result] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `2 EXP 960 * l = 2 EXP 512 * (2 EXP 448 * l)`] THEN
  ASM_SIMP_TAC[SHA256_CHAIN_TWO_WORDS;SHA256_MARKED_BOUND;ADD_ASSOC]);;
