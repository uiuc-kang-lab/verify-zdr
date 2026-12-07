(* The same physical allocation supports the full linked DH, HMAC and
   reader frame, together with the protected cipher and SHA receivers. *)
let noise_reader_complete_layout excluded expected theorem =
  let guard,_=dest_imp(concl(SPEC_ALL theorem)) in
  let assumptions,addresses=partition excluded (conjuncts guard) in
  if length assumptions<>expected || not(forall(fun t->subset(frees t)(map snd noise_reader_complete_allocation)) addresses)
  then failwith "unexpected native call or input condition in reader layout" else
  let goal=vsubst noise_reader_complete_allocation (list_mk_conj addresses) in
  prove(goal,REWRITE_TAC[candidate_hkdf_read_layout;candidate_hash_pair_layout;candidate_hash_value_layout;
    dalek_native_ladder_layout;dalek_loop_geometry;noise_snow_tail_layout;snow_decrypt_layout;
    ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let CANDIDATE_NOISE_READER_RFC7748_HKDF_LAYOUT =
  noise_reader_complete_layout
    (fun t->is_forall t || aconv t `~(x25519_rfc7748_value raw peer=0)`) 2
    CANDIDATE_NOISE_READER_RFC7748_HKDF_VALUES;;
