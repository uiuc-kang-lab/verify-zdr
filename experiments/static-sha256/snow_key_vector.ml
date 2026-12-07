(* RFC 8439 section 2.6.2, with its nonce expressed through the Snow u64 interface. *)
let SNOW_CHACHA20_POLY1305_KEY_VECTOR =
  let initial = `snow_chacha_initial (word 0x9f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180:int256) (word 0x0706050403020100:int64)` in
  let init = (REWRITE_CONV[snow_chacha_initial;chacha20_ietf_state] THENC NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) initial in
  let input = rhs(concl init) in
  let at n = list_mk_comb(`chacha20_rounds`,[mk_small_numeral n;input]) in
  let step state n =
    (GEN_REWRITE_CONV (RATOR_CONV o RAND_CONV) [num_CONV(mk_small_numeral n)] THENC
     REWRITE_CONV [CONJUNCT2 chacha20_rounds;state] THENC
     RAND_CONV(REWRITE_CONV[chacha20_columns;chacha20_quarter;LET_DEF;LET_END_DEF] THENC WORD_REDUCE_CONV) THENC
     REWRITE_CONV[chacha20_diagonals;chacha20_quarter;LET_DEF;LET_END_DEF] THENC WORD_REDUCE_CONV) (at n) in
  let permuted = List.fold_left step (REWRITE_CONV[CONJUNCT1 chacha20_rounds] (at 0)) (1--10) in
  prove(vsubst[initial,mk_var("v",type_of initial)]
    `snow_key_raw v = word 0x7194b24a27405081cc815f908ba0d58a /\
     snow_key_pad v = word 0x46a6d1fde2b8db08a50dfde337b633a8`,
    REWRITE_TAC[snow_key_raw;snow_key_pad;init;chacha20_block;permuted;chacha20_feedforward;snow_chacha_row] THEN
    CONV_TAC WORD_REDUCE_CONV);;
