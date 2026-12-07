(* A concrete writer, DH and SHA allocation realizes all address-only guards
   in the full first transcript path, including both fixed-base scratch spans. *)
let CANDIDATE_NOISE_WRITER_INITIAL_LAYOUT =
  let outer=0x60001000 in
  let address offset=mk_comb(`word:num->int64`,mk_small_numeral(outer+offset)) in
  let pointers=[-5104,`ms:int64`;912,`adapter:int64`;1040,`state:int64`;1232,`peer:int64`;
                1296,`dst:int64`;1424,`obj:int64`;1552,`shaobj:int64`;1936,`private:int64`] in
  let guard,_=dest_imp(concl(SPEC_ALL CANDIDATE_NOISE_WRITER_ENTRY_TO_DH_FROM_FIXED_BASE)) in
  let addresses,external_calls=partition (fun t->subset(frees t)(map snd pointers)) (conjuncts guard) in
  if length addresses < 10 || external_calls=[] then failwith "writer geometry missing" else
  let concrete=vsubst(map(fun (n,v)->address n,v) pointers)(list_mk_conj addresses) in
  prove(concrete,REWRITE_TAC[candidate_hash_pair_layout;ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
