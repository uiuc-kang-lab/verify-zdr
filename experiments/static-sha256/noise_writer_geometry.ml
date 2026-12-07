(* The writer's stack, output, two receiver objects and SHA workspace fit
   the address ranges used by the linked end-to-end return contract. *)
let CANDIDATE_NOISE_WRITER_RETURN_LAYOUT =
  let address n = mk_comb(`word:num->int64`,mk_small_numeral (0x60001000+n)) in
  let addresses = [0,`sp:int64`;640,`state:int64`;768,`dst:int64`;832,`receiver:int64`;
                   960,`shaobj:int64`;1120,`obj:int64`] in
  let guard,_ = dest_imp(concl(SPEC_ALL CANDIDATE_NOISE_WRITER_AUTHENTICATED_RETURN)) in
  let fixed = vsubst (map (fun (n,v)->address n,v) addresses) guard in
  assert(frees fixed=[]);
  prove(fixed,REWRITE_TAC[snow_encrypt_return_layout;candidate_hash_value_layout;ALL;ALLPAIRS;
                          NONOVERLAPPING_QFREE;aligned;DIMINDEX_64] THEN
       CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
       CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
