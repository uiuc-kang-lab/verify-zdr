(* Decode the single ciphertext snapshot used by the MAC into physical
   four-byte words and trailing bytes, in little-endian order. *)
let snow_open_word32 = new_definition
 `snow_open_word32 value i:int32 = word(value DIV 2 EXP (8*i))`;;

let snow_open_byte = new_definition
 `snow_open_byte value i:byte = word(value DIV 2 EXP (8*i))`;;

let snow_open_row4 = new_definition
 `snow_open_row4 value k = (snow_open_word32 value k, snow_open_word32 value (k+4),
      snow_open_word32 value (k+8), snow_open_word32 value (k+12))`;;

let snow_open_block = new_definition
 `snow_open_block value j = let k=64*j in
    (snow_open_row4 value k, snow_open_row4 value (k+16),
     snow_open_row4 value (k+32), snow_open_row4 value (k+48))`;;

let SNOW_OPEN_SNAPSHOT_WORD32 = prove
 (`!p n i value s. i+4<=n /\ read(memory :> bytes(p,n))(s:armstate)=value ==>
   read(memory :> bytes32(word_add p (word i)))s=snow_open_word32 value i`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[SNOW_OPEN_SLOT32;snow_open_word32;READ_COMPONENT_COMPOSE;VAL_WORD;DIMINDEX_32;
              ARITH_RULE `32=8*4`;READ_BYTES_DIV;READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i+4<=n ==> MIN(n-i) 4=4`]);;

let SNOW_OPEN_SNAPSHOT_BYTE = prove
 (`!p n i value s. i<n /\ read(memory :> bytes(p,n))(s:armstate)=value ==>
   read(memory :> bytes8(word_add p (word i)))s=snow_open_byte value i`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[SNOW_OPEN_SLOT8;snow_open_byte;READ_COMPONENT_COMPOSE;VAL_WORD;DIMINDEX_8;READ_BYTES_DIV] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8*1)`] THEN REWRITE_TAC[READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i<n ==> MIN(n-i) 1=1`]);;

let SNOW_OPEN_SNAPSHOT_BLOCK = prove
 (`!p n j value s. 64*(j+1)<=n /\ read (memory :> bytes(p,n))(s:armstate)=value ==>
  chacha20_words_at (chacha20_bulk_address p j) (snow_open_block value j) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[chacha20_words_at;chacha20_bulk_address;snow_open_block;snow_open_row4;LET_DEF;LET_END_DEF;
              GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC SNOW_OPEN_SNAPSHOT_WORD32 THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let SNOW_OPEN_SNAPSHOT_TAIL = prove
 (`!p q r value s. read(memory :> bytes(p,64*q+r))(s:armstate)=value ==>
   chacha20_stream_bytes (chacha20_bulk_address p q) r (\i. snow_open_byte value (64*q+i)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[chacha20_stream_bytes;chacha20_bulk_address;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SNOW_OPEN_SNAPSHOT_BYTE THEN EXISTS_TAC `64*q+r` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
