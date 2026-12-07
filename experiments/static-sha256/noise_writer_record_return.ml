(* Original Noise writer entry through the accepted return. The only
   execution antecedent is the linked fixed-base operation on scalar input.
   The shared secret, the two HKDF outputs, the nonce-zero ciphertext tag
   and the committed chaining key and transcript are calculated in order. *)
let CANDIDATE_NOISE_WRITER_RFC7748_RECORD =
  let original=SPEC_ALL CANDIDATE_NOISE_WRITER_RECORD_GATE in
  let sp=`word_add ms (word 5120):int64` in
  let pub=`word(x25519_rfc7748_value raw (word 9)):int256` in
  let input=`bytelist_of_num 32 (x25519_rfc7748_value raw peerkey)` in
  let transcript=vsubst[pub,`pub:int256`] `noise_handshake_public_hash prior pub` in
  let t1=vsubst[input,`input:byte list`] `word(FST(noise_hkdf_sha256 ck input)):int256`
  and t2=vsubst[input,`input:byte list`] `word(SND(noise_hkdf_sha256 ck input)):int256` in
  let half n=mk_icomb(mk_icomb(`word_subword:256 word->num#num->int128`,transcript),mk_pair(mk_small_numeral n,`128`)) in
  let dispatch=INST[sp,`sp:int64`;`adapter:int64`,`receiver:int64`;`shaobj:int64`,`hashobj:int64`;
    `ck:int256`,`k:int256`;input,`input:byte list`;pub,`pub:int256`;transcript,`transcript:int256`]
    (SPEC_ALL CANDIDATE_NOISE_WRITER_RECORD_DISPATCH) in
  let suffix=INST[sp,`sp:int64`;`adapter:int64`,`receiver:int64`;`cipher:int64`,`obj:int64`;
    pub,`pub:int256`;t1,`ck:int256`;t2,`k:int256`;half 0,`lo:int128`;half 128,`hi:int128`]
    (SPEC_ALL CANDIDATE_NOISE_WRITER_AUTHENTICATED_RETURN) in
  let rules=[NOISE_WRITER_GATE_HALVES;LENGTH_BYTELIST_OF_NUM;EQ_REFL;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;
    WORD_RULE `word_sub (word_add ms (word 5120)) (word 720):int64=word_add ms (word 4400)`;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o BETA_RULE o REWRITE_RULE rules in
  let first=norm original and middle=norm dispatch and last=norm suffix and stable=SPEC_ALL NOISE_WRITER_RECORD_DOMAIN_STABLE in
  let g1,e=dest_imp(concl first) and g2,f=dest_imp(concl middle) and g3,_=dest_imp(concl last) in
  let gro,_=dest_imp(concl stable) in
  let accept=`~(x25519_rfc7748_value raw peerkey = 0)` in
  let guard=list_mk_conj[g1;g2;g3;gro;accept] in
  let g1,gs=CONJ_PAIR(ASSUME guard) in let g2,gs=CONJ_PAIR gs in
  let g3,gs=CONJ_PAIR gs in let read_only,ok=CONJ_PAIR gs in
  let _,condition=strip_forall(snd(dest_imp(concl(norm stable)))) in
  let frame=rator(rator(snd(dest_conj(fst(dest_imp condition))))) in
  let preserved=MP stable read_only in
  let cover e th=let _,a=strip_comb e in
    let below=prove(list_mk_icomb "subsumed" [el 3 a;frame],SUBSUMED_MAYCHANGE_TAC) in
    let whole=MATCH_MP ENSURES_FRAME_SUBSUMED(CONJ below th) in
    BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ (norm preserved) whole)) in
  let prefix=cover e (MP first g1) and body=cover f (MP middle g2) in
  let prepare left right simplify=
    let _,a=strip_comb(concl left) and _,b=strip_comb(concl right) in let s=`s:armstate` in
    let goal=mk_forall(s,mk_imp(mk_comb(el 2 a,s),mk_comb(el 1 b,s))) in
    let link=prove(mk_imp(accept,goal),DISCH_TAC THEN BETA_TAC THEN
      REWRITE_TAC[noise_writer_record_domain;candidate_hkdf_hmac_domain;NOISE_WRITER_GATE_HALVES] THEN
      GEN_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN simplify) in
    MATCH_MP ENSURES_PRECONDITION_THM(CONJ (MP link ok) right) in
  let mid=prepare prefix body (MATCH_MP_TAC NOISE_WRITER_INPUT_BYTES THEN ASM_REWRITE_TAC[]) in
  let joined=MATCH_MP ENSURES_TRANS(CONJ prefix mid) in
  let tail=prepare joined (MP last g3) NO_TAC in
  GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ joined tail)));;
