(* A complete concrete layout for the selected method, including its clamping,
   255-round ladder, inversion stack, and canonical-output buffer. *)
let CLIENT_SNOW_DH_LAYOUT =
 let guard = fst(dest_imp(concl(SPEC_ALL CLIENT_SNOW_DH_RFC7748))) in
 let place (name,address) = mk_comb(`word:num->int64`,mk_small_numeral address),mk_var(name,`:int64`) in
 let assignment = map place ["sp",0x10004000;"bb",0x10003ff0;"low",0x10003bb0;
   "asp",0x10003f30;"work",0x10003b20;"snowsp",0x10004190;"obj",0x10010000;"peerbuf",0x10020000;"out",0x10030000] in
 prove(vsubst assignment guard,
   REWRITE_TAC[client_noise_snow_tail_layout;client_dalek_native_ladder_layout;dalek_loop_geometry;ALL;ALLPAIRS;aligned;
               NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
