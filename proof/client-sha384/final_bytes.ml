(* FIPS 180-4 section 5.1.2 for byte-aligned messages. OpenSSL counts bits in
   two 64-bit words and emits the more significant word first. *)
let sha384_padding = new_definition
 `sha384_padding n =
   CONS (word 128:byte)
     (APPEND (REPLICATE (if n MOD 128<112 then 111-n MOD 128 else 239-n MOD 128) (word 0))
       (APPEND (REVERSE(bytelist_of_num 8 ((8*n) DIV 2 EXP 64)))
               (REVERSE(bytelist_of_num 8 (8*n)))))`;;
let SHA384_PADDING_LENGTH = prove
 (`!n. n+LENGTH(sha384_padding n)=128*(n DIV 128+(if n MOD 128<112 then 1 else 2))`,
  GEN_TAC THEN REWRITE_TAC[sha384_padding;LENGTH;LENGTH_APPEND;LENGTH_REPLICATE;LENGTH_REVERSE;LENGTH_BYTELIST_OF_NUM] THEN
  MP_TAC(SPECL[`n:num`;`128`] DIVISION) THEN REWRITE_TAC[ARITH] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let SHA384_PADDED_BYTES = prove
 (`!tail k. LENGTH tail<128 ==>
    num_of_bytelist(APPEND tail (sha384_padding (128*k+LENGTH tail))) =
    sha384_marked (num_of_bytelist tail) (LENGTH tail) +
    (if LENGTH tail<112 then 2 EXP 896 else 2 EXP 1920) *
    sha384_trailer (word((8*(128*k+LENGTH tail)) DIV 2 EXP 64)) (word(8*(128*k+LENGTH tail)))`,
  let append=prove(`!xs ys. num_of_bytelist(APPEND xs ys)=num_of_bytelist xs + 256 EXP (LENGTH xs)*num_of_bytelist ys`,
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;num_of_bytelist;LENGTH;EXP] THEN ARITH_TAC) in
  let zeros=prove(`!k. num_of_bytelist(REPLICATE k (word 0))=0`,
    INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE;num_of_bytelist;VAL_WORD_0;ARITH]) in
  let octets=prove(`!a b c d e f g h:byte. num_of_bytelist [a;b;c;d;e;f;g;h] =
     val(word_join (word_join (word_join h g:int16) (word_join f e:int16):int32)
                   (word_join (word_join d c:int16) (word_join b a:int16):int32):int64)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[num_of_bytelist] THEN
    SIMP_TAC[VAL_WORD_JOIN_SIMPLE;DIMINDEX_8;DIMINDEX_16;DIMINDEX_32;DIMINDEX_64;ARITH] THEN CONV_TAC NUM_RING) in
  let ordered=prove(`!l:byte list. LENGTH l=8 ==> num_of_bytelist(REVERSE l) =
       val(word_bytereverse(word(num_of_bytelist l):int64))`,
    GEN_TAC THEN REWRITE_TAC[ARITH_RULE `8=SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC 0)))))))`;LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REVERSE;APPEND;octets;WORD_VAL] THEN AP_TERM_TAC THEN CONV_TAC BITBLAST_RULE) in
  let endian=prove(`!n. num_of_bytelist(REVERSE(bytelist_of_num 8 n))=val(word_bytereverse(word n:int64))`,
    GEN_TAC THEN MP_TAC(SPEC `bytelist_of_num 8 n` ordered) THEN
    REWRITE_TAC[LENGTH_BYTELIST_OF_NUM;NUM_OF_BYTELIST_OF_NUM;ARITH_RULE `256 EXP 8=2 EXP 64`;GSYM DIMINDEX_64;WORD_MOD_SIZE]) in
  let radix=prove(`!a b. 256 EXP a*(256*(256 EXP b*x))=2 EXP(8*(a+1+b))*x`,
    REPEAT GEN_TAC THEN REWRITE_TAC[MULT_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXP_MULT;ARITH_RULE `2 EXP 8=256`;EXP_ADD;EXP_1;MULT_ASSOC]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[sha384_padding;sha384_marked;sha384_trailer;append;num_of_bytelist;LENGTH_REPLICATE;
    LENGTH_BYTELIST_OF_NUM;LENGTH_REVERSE;zeros;endian;VAL_WORD;DIMINDEX_8;ARITH;ADD_CLAUSES;LEFT_ADD_DISTRIB;radix] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD;MOD_LT;ARITH] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `p<112 ==> 8*(p+1+(111-p))=896`;ARITH_RULE `p<128 ==> 8*(p+1+(239-p))=1920`;
    EXP_MULT;ARITH_RULE `2 EXP 8=256`;ADD_ASSOC;MULT_SYM] THEN
  ASM_SIMP_TAC[ARITH_RULE `p<112 ==> (p*8+8)+(111-p)*8=896`;
               ARITH_RULE `p<128 ==> (p*8+8)+(239-p)*8=1920`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;

let sha384_reference_final = new_definition
 `sha384_reference_final initial tail k =
    let bytes=num_of_bytelist(APPEND tail (sha384_padding (128*k+LENGTH tail))) in
    if LENGTH tail<112 then sha512_fips_block initial (sha512_packed_msg bytes)
    else sha512_fips_block
      (sha512_fips_block initial (sha512_packed_msg(bytes MOD 2 EXP 1024)))
      (sha512_packed_msg(bytes DIV 2 EXP 1024))`;;

let SHA384_REFERENCE_FINAL = prove
 (`!st tail k. LENGTH tail<128 ==>
   sha384_reference_final st tail k =
   sha384_final_state st (num_of_bytelist tail) (LENGTH tail)
     (word((8*(128*k+LENGTH tail)) DIV 2 EXP 64)) (word(8*(128*k+LENGTH tail)))`,
  let marked_bound=prove(`!tail:byte list. LENGTH tail<128 ==>
       sha384_marked (num_of_bytelist tail) (LENGTH tail)<2 EXP 1024`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[sha384_marked] THEN
    MP_TAC(SPEC `tail:byte list` NUM_OF_BYTELIST_BOUND) THEN
    REWRITE_TAC[ARITH_RULE `256=2 EXP 8`;GSYM EXP_MULT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `2 EXP(8*LENGTH(tail:byte list)+8)<=2 EXP 1024` MP_TAC THENL
     [REWRITE_TAC[LE_EXP;ARITH] THEN ASM_ARITH_TAC;
      REWRITE_TAC[EXP_ADD;ARITH_RULE `2 EXP 8=256`] THEN ASM_ARITH_TAC]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[sha384_reference_final;sha384_final_state;LET_DEF;LET_END_DEF;SHA384_PADDED_BYTES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[sha384_final_block;ADD_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 1920*n=2 EXP 1024*(2 EXP 896*n)`] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD;DIV_MULT_ADD;EXP_EQ_0;ARITH_EQ;MOD_LT;DIV_LT;marked_bound;ADD_CLAUSES]);;
