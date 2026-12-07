(* An address witness for the two actual Noise-to-Snow calling conventions.
   The same incoming Noise SP is used for both role examples. HKDF and Snow
   reuse its lower stack space at different points in the execution. *)
let CANDIDATE_NOISE_HANDSHAKE_CALL_GEOMETRY =
  let sp=`word 0x80000000:int64` and key=`word 0x81000000:int64`
  and message=`word 0x82000000:int64` in
  let off p n = list_mk_comb(`word_add:int64->int64->int64`,[p;mk_comb(`word:num->int64`,mk_small_numeral n)])
  and below n = list_mk_comb(`word_sub:int64->int64->int64`,[sp;mk_comb(`word:num->int64`,mk_small_numeral n)]) in
  let hkdf=[below 720,`ms:int64`;`word 0x83000000:int64`,`receiver:int64`;
            `word 0x84000000:int64`,`hashobj:int64`;`word 0x85000000:int64`,`ck:int64`;key,`cipher:int64`] in
  let encrypt=[below 608,`sp:int64`;key,`key:int64`;off sp 32,`ad:int64`;off sp 224,`dst:int64`;`word 16:int64`,`cap:int64`]
  and decrypt=[below 1056,`stack:int64`;key,`key:int64`;off sp 160,`ad:int64`;off message 32,`cipher:int64`;
               off sp 543,`dst:int64`;off sp 352,`result:int64`;`word 0:int64`,`cap:int64`] in
  let guard env th = vsubst env (fst(dest_imp(concl(SPEC_ALL th)))) in
  let goals=[guard hkdf CANDIDATE_WRITER_HKDF_TO_SNOW;guard hkdf CANDIDATE_READER_HKDF_TO_SNOW;
             guard encrypt CANDIDATE_SNOW_ENCRYPT_EMPTY_HANDSHAKE_RFC8439;guard decrypt CANDIDATE_SNOW_DECRYPT_MATCH] in
  prove(mk_forall(`input:byte list`,mk_imp(`LENGTH (input:byte list)=32`,list_mk_conj goals)),
    GEN_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[candidate_hkdf_write_layout;candidate_hkdf_read_layout;snow_encrypt_return_layout;
      snow_decrypt_layout;ALL;ALLPAIRS;NONOVERLAPPING_QFREE;aligned;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
