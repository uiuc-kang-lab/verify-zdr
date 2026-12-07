(* Both installations of the caller's scalar and the two zero-key
   retirements use the same mathematical basepoint, encoded little-endian. *)
let CANDIDATE_NOISE_WRITER_SHARED_SECRET_RFC7748 =
  GEN_ALL(INST[`word(x25519_rfc7748_value raw (word 9)):int256`,`pub:int256`;
               `word(x25519_rfc7748_value (word 0) (word 9)):int256`,`retired:int256`]
    (SPEC_ALL CANDIDATE_NOISE_WRITER_SHARED_SECRET));;

let noise_writer_shared_layout execution count theorem =
  let predicate,_=dest_imp(concl(SPEC_ALL theorem)) in
  let at n=mk_comb(`word:num->int64`,mk_small_numeral(0x60001000+n)) in
  let pointers=[-5120,`ms:int64`;912,`adapter:int64`;1040,`state:int64`;1232,`peer:int64`;
                1296,`dst:int64`;1424,`obj:int64`;1552,`shaobj:int64`;1936,`private:int64`] in
  let calls,layout=partition execution (conjuncts predicate) in
  if length calls<>count || not(forall(fun t->subset(frees t)(map snd pointers)) layout) then failwith "unexpected writer layout or call premises" else
  let goal=vsubst(map(fun (n,v)->at n,v)pointers)(list_mk_conj layout) in
  prove(goal,REWRITE_TAC[candidate_hash_pair_layout;dalek_native_ladder_layout;dalek_loop_geometry;
    noise_snow_tail_layout;ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let CANDIDATE_NOISE_WRITER_SHARED_LAYOUT =
  let native t=let h,_=strip_comb t in is_const h && fst(dest_const h)="ensures" in
  noise_writer_shared_layout native 4 CANDIDATE_NOISE_WRITER_SHARED_SECRET_RFC7748;;
