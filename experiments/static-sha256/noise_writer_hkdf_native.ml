(* On the nonzero path all three HMAC calls consume the actual CK and RFC
   contribution from this writer invocation. The native schedule returns at
   writer +308 with the first two Noise HKDF outputs in their real slots. *)
let CANDIDATE_NOISE_WRITER_RFC7748_HKDF_SHA256 =
  let first=SPEC_ALL CANDIDATE_NOISE_WRITER_SHARED_GATE in
  let actual=`bytelist_of_num 32 (x25519_rfc7748_value raw peerkey)` in
  let hkdf=REWRITE_RULE[NOISE_DH_WRITE_IMAGE;LENGTH_BYTELIST_OF_NUM;EQ_REFL]
    (INST[`word_add ms (word 4400):int64`,`ms:int64`;`adapter:int64`,`receiver:int64`;
     `shaobj:int64`,`obj:int64`;`state:int64`,`ck:int64`;`ck:int256`,`k:int256`;actual,`input:byte list`]
      (SPEC_ALL CANDIDATE_HKDF_WRITE_NATIVE)) in
  let stable=SPEC_ALL NOISE_WRITER_HKDF_DOMAIN_STABLE in
  let g1,e=dest_imp(concl first) and g2,f=dest_imp(concl hkdf) and g3,_=dest_imp(concl stable) in
  let _,a=strip_comb e and _,b=strip_comb f in
  let accept=`~(x25519_rfc7748_value raw peerkey = 0)` in
  let guard=list_mk_conj[g1;g2;g3;accept] in
  let g1,rest=CONJ_PAIR(ASSUME guard) in let g2,rest=CONJ_PAIR rest in let g3,ok=CONJ_PAIR rest in
  let rules=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let wider=prove(list_mk_icomb "subsumed" [el 3 a;noise_writer_hkdf_frame],REWRITE_TAC rules THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SUBSUMED_MAYCHANGE_TAC) in
  let covered=MATCH_MP ENSURES_FRAME_SUBSUMED (CONJ wider (MP first g1)) in
  let prefix=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ (MP stable g3) covered)) in
  let mid=el 2(snd(strip_comb(concl prefix))) in
  let s=`s:armstate` in
  let exact=prove(mk_imp(accept,mk_forall(s,mk_imp(mk_comb(mid,s),mk_comb(el 1 b,s)))),
    DISCH_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    BETA_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NOISE_WRITER_INPUT_BYTES THEN ASM_REWRITE_TAC[]) in
  let prepared=MATCH_MP ENSURES_PRECONDITION_THM (CONJ (MP exact ok) (MP hkdf g2)) in
  GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ prefix prepared)));;

let CANDIDATE_NOISE_WRITER_RFC7748_HKDF_LAYOUT =
  let guard,_=dest_imp(concl(SPEC_ALL CANDIDATE_NOISE_WRITER_RFC7748_HKDF_SHA256)) in
  let allocation=[-5120,`ms:int64`;912,`adapter:int64`;1040,`state:int64`;1232,`peer:int64`;
                  1296,`dst:int64`;1424,`obj:int64`;1552,`shaobj:int64`;1936,`private:int64`] in
  let excluded t=is_forall t || aconv t `~(x25519_rfc7748_value raw peerkey=0)` in
  let assumptions,addresses=partition excluded (conjuncts guard) in
  if length assumptions<>2 || not(forall(fun t->subset(frees t)(map snd allocation)) addresses)
  then failwith "expected one fixed-base rule and a nonzero contribution" else
  let at n=mk_comb(`word:num->int64`,mk_small_numeral(0x60001000+n)) in
  let goal=vsubst(map(fun (n,p)->at n,p)allocation)(list_mk_conj addresses) in
  prove(goal,REWRITE_TAC[candidate_hkdf_write_layout;candidate_hash_pair_layout;dalek_native_ladder_layout;
    dalek_loop_geometry;noise_snow_tail_layout;ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
