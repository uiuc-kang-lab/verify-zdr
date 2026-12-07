let client_writer_record_from_public first pub =
 let native=`word(x25519_rfc7748_value raw peerkey):int256` in
 let mix=mk_icomb(mk_icomb(`noise_handshake_public_hash`,`prior:int256`),pub) in
 let half w n=mk_icomb(mk_icomb(`word_subword:256 word->num#num->int128`,w),mk_pair(mk_small_numeral n,`128`)) in
 let body=INST[`T`,`present:bool`;`word_add ms (word 3968):int64`,`bs:int64`;`adapter:int64`,`receiver:int64`;
     `shaobj:int64`,`hashobj:int64`;`cipher:int64`,`cipherobj:int64`;`ck:int256`,`oldck:int256`;
     pub,`pub:int256`;half mix 0,`lo:int128`;half mix 128,`hi:int128`;half native 0,`low:int128`;half native 128,`high:int128`]
     (SPEC_ALL CANDIDATE_CLIENT_WRITER_SHARED_RETURN) in
 let rules=[CLIENT_WRITER_GATE_HALVES;CLIENT_GATE_RFC7748_ZERO;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] in
 let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
 let body=norm body and stable=SPEC_ALL CLIENT_WRITER_APPLICATION_DOMAIN_STABLE in
 let guard1,en=dest_imp(concl first) and guard2,_=dest_imp(concl body) and ro,_=dest_imp(concl stable) in
 let guard=list_mk_conj[guard1;guard2;ro] in
 let one,rest=CONJ_PAIR(ASSUME guard) in let two,three=CONJ_PAIR rest in
 let permitted=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
 let wider=prove(list_mk_icomb "subsumed"[rand en;client_writer_application_frame], REWRITE_TAC permitted THEN SUBSUMED_MAYCHANGE_TAC) in
 let source=MATCH_MP ENSURES_FRAME_SUBSUMED (CONJ wider (MP first one)) in
 let prefix=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ(MP stable three)source)) in
 let last=MP body two in let args th=snd(strip_comb(concl th)) in let s=`s:armstate` in
 let imply=list_mk_forall([s],mk_imp(mk_comb(el 2(args prefix),s),mk_comb(el 1(args last),s))) in
 let carry=prove(imply,GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[client_writer_application_domain;noise_dh_lanes] THEN
   REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[]) in
 let next=MATCH_MP ENSURES_PRECONDITION_THM (CONJ carry last) in
 GEN_ALL(DISCH guard (MATCH_MP ENSURES_TRANS (CONJ prefix next)));;



let CLIENT_WRITER_RECORD_FROM_FIXED_BASE_RULE =
  client_writer_record_from_public (SPEC_ALL CLIENT_NOISE_WRITER_SHARED_FROM_FIXED_BASE_RULE)
    `word(x25519_rfc7748_value raw (word 9)):int256`;;

(* Place the cipher receiver beyond the writer, scalar, peer, DH receiver,
   SHA receiver and destination. The full set of call and image ranges at
   the original writer entry admits this common allocation. *)
let client_writer_return_allocation =
  let at n=mk_comb(`word:num->int64`,mk_small_numeral(0x60001000+n)) in
  map(fun (offset,pointer)->at offset,pointer)
    [-5120,`ms:int64`;912,`adapter:int64`;1040,`state:int64`;1232,`peer:int64`;
     1296,`dst:int64`;1424,`obj:int64`;1552,`shaobj:int64`;1936,`private:int64`;2160,`cipher:int64`];;

let client_writer_return_layout excluded expected theorem =
  let guard,_=dest_imp(concl(SPEC_ALL theorem)) in
  let assumptions,addresses=partition excluded (conjuncts guard) in
  if length assumptions<>expected || not(forall(fun t->subset(frees t)(map snd client_writer_return_allocation)) addresses)
  then failwith "unexpected native call or input condition in writer layout" else
  let goal=vsubst client_writer_return_allocation (list_mk_conj addresses) in
  prove(goal,REWRITE_TAC[client_writer_kdf_record_layout;client_writer_record_layout;client_hkdf_layout;client_hmac_layout;client_seal_layout;client_snow_encrypt_return_layout;client_initial_sha_layout;
    client_dalek_native_ladder_layout;dalek_loop_geometry;client_noise_snow_tail_layout;
    client_writer_crypto_regions;PAIRWISE;ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let CLIENT_WRITER_FROM_ENTRY_LAYOUT = client_writer_return_layout is_forall 1 CLIENT_WRITER_RECORD_FROM_FIXED_BASE_RULE;;
