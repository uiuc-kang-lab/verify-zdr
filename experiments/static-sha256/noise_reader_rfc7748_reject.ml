let NOISE_READER_STATE_SNAPSHOT =
  GEN_ALL(CONV_RULE(DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NUM_MULT_CONV)
   (REWRITE_RULE[HASH_TRANSCRIPT_READ_WORDS] (SPECL[`state:int64`;`32`;`32`;`s:armstate`] SHA256_BUFFER_APPEND)));;

(* The actual public reader returns None and restores its previous state on
   a zero RFC 7748 contribution, for all private scalars and wire peers. *)
let CANDIDATE_NOISE_READER_RFC7748_REJECT_RETURN =
  let gate=SPEC_ALL CANDIDATE_NOISE_READER_RFC7748_GATE in
  let zero=`x25519_rfc7748_value raw peer=0` in
  let exit=INST[`word_add ms (word 5120):int64`,`sp:int64`;`0xb06660`,`pc:num`;
    `val(oldkey:int256) + 2 EXP 256 * val(prior:int256)`,`oldstate:num`] (SPEC_ALL CANDIDATE_NOISE_READER_DH_ZERO_RESTORE) in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let exit=norm exit in let g1,e=dest_imp(concl gate) and g2,f=dest_imp(concl exit) in
  let _,a=strip_comb e and _,b=strip_comb f in let s=`s:armstate` in
  let link=prove(mk_imp(zero,mk_forall(s,mk_imp(mk_comb(el 2 a,s),mk_comb(el 1 b,s)))),
    DISCH_TAC THEN BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[NOISE_READER_STATE_SNAPSHOT]) in
  let guard=list_mk_conj[g1;g2;zero] in let p,rest=CONJ_PAIR(ASSUME guard) in let q,z=CONJ_PAIR rest in
  let last=MATCH_MP ENSURES_PRECONDITION_THM(CONJ (MP link z)(MP exit q)) in
  GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ(MP gate p)last)));;
