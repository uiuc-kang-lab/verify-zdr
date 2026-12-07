(* Decoder coverage in the unmodified, pinned upstream AArch64 model. *)
let CANDIDATE_CHACHA20_DECODE_GAPS = prove
 (`decode (word 0x1e2700e0) = NONE /\ decode (word 0x1e2700c1) = NONE /\
   decode (word 0x1e270020) = NONE /\ decode (word 0x1e2701c1) = NONE /\
   decode (word 0x1e2701c2) = NONE /\ decode (word 0x1e270183) = NONE`,
  REPEAT CONJ_TAC THEN CONV_TAC (LAND_CONV (GEN_REWRITE_CONV I [decode] THENC BITMATCH_SEQ_CONV)) THEN REFL_TAC);;

let CANDIDATE_CHACHA20_ELF_DECODE_GAPS = prove
 (`decode (word (num_of_bytelist (SUB_LIST (432,4) candidate_chacha_block_mc))) = NONE /\
   decode (word (num_of_bytelist (SUB_LIST (436,4) candidate_chacha_block_mc))) = NONE /\
   decode (word (num_of_bytelist (SUB_LIST (548,4) candidate_chacha_apply_mc))) = NONE /\
   decode (word (num_of_bytelist (SUB_LIST (560,4) candidate_chacha_apply_mc))) = NONE /\
   decode (word (num_of_bytelist (SUB_LIST (572,4) candidate_chacha_apply_mc))) = NONE /\
   decode (word (num_of_bytelist (SUB_LIST (608,4) candidate_chacha_apply_mc))) = NONE`,
  REPEAT CONJ_TAC THEN REWRITE_TAC[candidate_chacha_block_mc;candidate_chacha_apply_mc] THEN
  CONV_TAC (ONCE_DEPTH_CONV SUB_LIST_CONV) THEN REWRITE_TAC[num_of_bytelist] THEN
  CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV (DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)))) THEN
  REWRITE_TAC[ CANDIDATE_CHACHA20_DECODE_GAPS ]);;

let CANDIDATE_DALEK_FINAL_SELECT_DECODE_GAP = prove
 (`!i. i < 17 ==>
    (decode (word (num_of_bytelist (SUB_LIST (596+4*i,4) candidate_dalek_mul_mc))) = NONE <=> i = 11)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[candidate_dalek_mul_mc] THEN CONV_TAC (ONCE_DEPTH_CONV SUB_LIST_CONV) THEN
  REWRITE_TAC[num_of_bytelist] THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC (ONCE_DEPTH_CONV DECODE_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV (GEN_REWRITE_CONV I [decode] THENC BITMATCH_SEQ_CONV)) THEN
  REWRITE_TAC[option_DISTINCT]);;
