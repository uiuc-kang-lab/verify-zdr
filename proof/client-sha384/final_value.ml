(* A buffer is expressed as the little-endian integer read from its bytes.
   SHA-512 consumes each eight-byte group as a big-endian message word. *)
let sha512_packed_msg = new_definition
 `sha512_packed_msg buffer j = word_bytereverse(sha512_word_at buffer (8*j))`;;
let sha384_marked = new_definition
 `sha384_marked prefix used = prefix + 128 * 2 EXP (8*used)`;;
let sha384_trailer = new_definition
 `sha384_trailer (hi:int64) (lo:int64) =
    val(word_bytereverse hi) + 2 EXP 64 * val(word_bytereverse lo)`;;
let sha384_final_block = new_definition
 `sha384_final_block prefix hi lo = prefix + 2 EXP 896 * sha384_trailer hi lo`;;

let SHA512_PACKED_INPUT = prove
 (`!src buffer s. read (memory :> bytes(src,128)) s=buffer ==>
                 sha512_input_at src (sha512_packed_msg buffer) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY(fun i ->
    let word=CONV_RULE NUM_REDUCE_CONV(SPECL[`src:int64`;mk_small_numeral(8*i);`128`;`s:armstate`]
      SHA512_READ_WORD_SLICE) in
    ASSUME_TAC(REWRITE_RULE[ASSUME `read (memory :> bytes(src,128)) s=buffer`;WORD_ADD_0] word)) (0--15) THEN
  REWRITE_TAC[sha512_input_at;sha512_packed_msg;WORD_BYTEREVERSE_BYTEREVERSE] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);SHA512_PAIR_VIEWS;WORD_ADD_ASSOC_CONSTS;WORD_ADD_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0]);;

let SHA512_READ_JOIN = prove
 (`!a m n s. read (memory :> bytes(a,m+n)) s =
    read (memory :> bytes(a,m)) s + 2 EXP (8*m)*read (memory :> bytes(word_add a (word m),n)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE]);;

let SHA384_PAD_MARKED_VALUE = prove
 (`!s base used size prefix. used<size /\ read (memory :> bytes(base,used)) s=prefix /\
    read (memory :> bytes8(word_add base (word used))) s=word 128 /\
    read (memory :> bytes(word_add base (word(used+1)),size-(used+1))) s=0
    ==> read (memory :> bytes(base,size)) s=sha384_marked prefix used`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
    [MATCH_MP (ARITH_RULE `u<m ==> m=u+(1+(m-(u+1)))`) (ASSUME `used<size`)] THEN
  ASM_REWRITE_TAC[SHA512_READ_JOIN;READ_MEMORY_BYTES_BYTES8;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
                  sha384_marked;MULT_CLAUSES;ADD_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC);;

let SHA384_FINAL_BLOCK_VALUE = prove
 (`!s base prefix hi lo.
    read (memory :> bytes(base,112)) s=prefix /\
    read (memory :> bytes64(word_add base (word 112))) s=word_bytereverse hi /\
    read (memory :> bytes64(word_add base (word 120))) s=word_bytereverse lo
    ==> read (memory :> bytes(base,128)) s=sha384_final_block prefix hi lo`,
  let read64=prove(`!a s. read (memory :> bytes(a,8)) s=val(read (memory :> bytes64 a) s)`,
    REWRITE_TAC[BYTES64_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_64;ARITH] THEN CONV_TAC NUM_REDUCE_CONV) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
     [ARITH_RULE `128=112+(8+8)`] THEN
  ASM_REWRITE_TAC[SHA512_READ_JOIN;read64;sha384_final_block;sha384_trailer;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* The public compressor reads 80 FIPS round constants and one zero
   terminator. A single memory fact lets callers carry that read-only
   table through disjoint stack, context and output writes. *)
let sha512_constant_image =
  let raw=load_file(Sys.getenv "ZDR_CLIENT_SHA512_CONSTANTS") in
  if Bytes.length raw<>640 then failwith "wrong SHA-512 table size";
  let n=ref (Num.num_of_int 0) in
  for i=639 downto 0 do
    n:=Num.num_of_int 256 */ !n +/ Num.num_of_int(Char.code(Bytes.get raw i))
  done;
  new_definition(vsubst[mk_numeral !n,`value:num`]`sha512_constant_image=(value:num)`);;

let SHA384_PUBLIC_TABLE = prove
 (`!s. read (memory :> bytes(word 0x2ff200,648)) s=sha512_constant_image ==>
       sha512_fips_constants_at s /\ read (memory :> bytes64(word 0x2ff480)) s=word 0`,
  GEN_TAC THEN DISCH_TAC THEN
  let fixed=ASSUME `read (memory :> bytes(word 0x2ff200,648)) s=sha512_constant_image` in
  let solve i =
    let th=CONV_RULE (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) (SPECL[`word 0x2ff200:int64`;mk_small_numeral(8*i);`648`;`s:armstate`] SHA512_READ_WORD_SLICE) in
    ASSUME_TAC(CONV_RULE (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)
      (REWRITE_RULE[fixed;sha512_word_at;sha512_constant_image] th)) in
  MAP_EVERY solve (0--80) THEN REWRITE_TAC[sha512_fips_constants_at] THEN CONJ_TAC THENL [ALL_TAC;ASM_REWRITE_TAC[]] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);SHA512_PAIR_VIEWS;sha512_fips_k] THEN
  CONV_TAC (DEPTH_CONV EL_CONV) THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[]);;
