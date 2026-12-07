let chacha20_stream_block_byte = new_definition
 `chacha20_stream_block_byte ((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)) i =
    word_subword (EL (i DIV 4) [a0:int32;a1;a2;a3;b0;b1;b2;b3;c0;c1;c2;c3;d0;d1;d2;d3])
                 (8*(i MOD 4),8):byte`;;

let CHACHA20_STREAM_BLOCK_BYTES = prove
 (`!p v s. chacha20_words_at p v s ==> chacha20_stream_bytes p 64 (chacha20_stream_block_byte v) s`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_words_at;chacha20_stream_bytes;chacha20_stream_block_byte] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY MEMORY_SPLIT_TAC [3;4] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;
