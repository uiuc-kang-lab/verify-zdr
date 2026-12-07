let NOISE_READER_INPUT_BYTES = prove
 (`!p n s. read (memory :> bytes256 p) s = word n ==>
           read (memory :> bytes(p,32)) s = num_of_bytelist(bytelist_of_num 32 n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `val:int256->num`) THEN
  REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256;
              VAL_WORD;NUM_OF_BYTELIST_OF_NUM] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Bind all three HMAC messages and the two Snow tag outcomes to the original
   wire and private scalar. Code and immutable method bindings cross the DH
   call under a frame disjoint from the reader's saved data. *)
let noise_reader_after_dh body =
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o BETA_RULE o REWRITE_RULE
    [NOISE_WRITER_GATE_HALVES;LENGTH_BYTELIST_OF_NUM;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let gate=norm(SPEC_ALL CANDIDATE_NOISE_READER_RFC7748_GATE) and body=norm body in
  let stable=SPEC_ALL NOISE_READER_RECORD_DOMAIN_STABLE in
  let g1,e=dest_imp(concl gate) and g2,f=dest_imp(concl body) and geo,_=dest_imp(concl stable) in
  let nz=`~(x25519_rfc7748_value raw peer = 0)` in
  let guard=list_mk_conj[g1;g2;geo;nz] in let p,last=CONJ_PAIR(ASSUME guard) in
  let q,rest=CONJ_PAIR last in let ds,nonzero=CONJ_PAIR rest in
  let _,a=strip_comb e and _,b=strip_comb f in
  let ds=norm(MP stable ds) in let _,after=strip_forall(concl ds) in
  let frame=rator(rator(snd(dest_conj(fst(dest_imp after))))) in
  let expanded=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let wider=prove(list_mk_icomb "subsumed" [el 3 a;frame],REWRITE_TAC expanded THEN SUBSUMED_MAYCHANGE_TAC) in
  let both=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ ds(MATCH_MP ENSURES_FRAME_SUBSUMED(CONJ wider(MP gate p))))) in
  let _,full=strip_comb(concl both) in let s=`s:armstate` in
  let link=prove(mk_imp(nz,mk_forall(s,mk_imp(mk_comb(el 2 full,s),mk_comb(el 1 b,s)))),
    DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[noise_reader_record_domain;candidate_hkdf_hmac_domain] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[NOISE_READER_STATE_SNAPSHOT] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NOISE_READER_INPUT_BYTES THEN ASM_REWRITE_TAC[]) in
  let run=MATCH_MP ENSURES_PRECONDITION_THM(CONJ (MP link nonzero) (MP body q)) in
  GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ both run)));;

let CANDIDATE_NOISE_READER_RFC7748_HKDF_VALUES =
  let input=`bytelist_of_num 32 (x25519_rfc7748_value raw peer)` in
  noise_reader_after_dh (INST[`word_add ms (word 4400):int64`,`ms:int64`;`shaobj:int64`,`obj:int64`;
    `adapter:int64`,`receiver:int64`;`state:int64`,`ck:int64`;`oldkey:int256`,`k:int256`;
    input,`input:byte list`;`noise_handshake_public_hash prior peer`,`ad:int256`]
    (SPEC_ALL CANDIDATE_NOISE_READER_HKDF_SAVED_VALUES));;
