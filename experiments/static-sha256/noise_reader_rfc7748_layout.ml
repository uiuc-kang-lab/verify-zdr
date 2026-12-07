let noise_reader_rfc7748_layout theorem =
  let predicate,_=dest_imp(concl(SPEC_ALL theorem)) in
  let at n=mk_comb(`word:num->int64`,mk_small_numeral(0x60001000+n)) in
  let pointers=[-5120,`ms:int64`;912,`adapter:int64`;1040,`state:int64`;1232,`packet:int64`;
                1296,`out:int64`;1424,`obj:int64`;1552,`shaobj:int64`;1936,`private:int64`] in
  let calls,layout=partition (fun t->aconv t noise_writer_fixed_base_rule) (conjuncts predicate) in
  if length calls<>1 || not(forall(fun t->subset(frees t)(map snd pointers)) layout) then failwith "unexpected reader layout or call premises" else
  let goal=vsubst(map(fun (n,v)->at n,v)pointers)(list_mk_conj layout) in
  prove(goal,REWRITE_TAC[candidate_hash_pair_layout;dalek_native_ladder_layout;dalek_loop_geometry;
    noise_snow_tail_layout;ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let CANDIDATE_NOISE_READER_RFC7748_GATE_LAYOUT =
  noise_reader_rfc7748_layout CANDIDATE_NOISE_READER_RFC7748_GATE;;
