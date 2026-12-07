(* Place the cipher receiver beyond the writer, scalar, peer, DH receiver,
   SHA receiver and destination. The full set of call and image ranges at
   the original writer entry admits this common allocation. *)
let noise_writer_record_allocation =
  let at n=mk_comb(`word:num->int64`,mk_small_numeral(0x60001000+n)) in
  map(fun (offset,pointer)->at offset,pointer)
    [-5120,`ms:int64`;912,`adapter:int64`;1040,`state:int64`;1232,`peer:int64`;
     1296,`dst:int64`;1424,`obj:int64`;1552,`shaobj:int64`;1936,`private:int64`;2160,`cipher:int64`];;

let noise_writer_record_layout excluded expected theorem =
  let guard,_=dest_imp(concl(SPEC_ALL theorem)) in
  let assumptions,addresses=partition excluded (conjuncts guard) in
  if length assumptions<>expected || not(forall(fun t->subset(frees t)(map snd noise_writer_record_allocation)) addresses)
  then failwith "unexpected native call or input condition in writer layout" else
  let goal=vsubst noise_writer_record_allocation (list_mk_conj addresses) in
  prove(goal,REWRITE_TAC[candidate_hkdf_write_layout;candidate_hash_pair_layout;candidate_hash_value_layout;
    dalek_native_ladder_layout;dalek_loop_geometry;noise_snow_tail_layout;snow_encrypt_return_layout;
    ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let CANDIDATE_NOISE_WRITER_RFC7748_RECORD_LAYOUT =
  noise_writer_record_layout (fun t->is_forall t || aconv t `~(x25519_rfc7748_value raw peerkey=0)`)
    2 CANDIDATE_NOISE_WRITER_RFC7748_RECORD;;
