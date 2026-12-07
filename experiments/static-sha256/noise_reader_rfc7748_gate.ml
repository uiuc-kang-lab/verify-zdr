(* The shared point from the completed RFC 7748 ladder drives the physical
   zero test at reader +116. The saved transcript and caller registers cross
   the test and remain available to either return path. *)
let CANDIDATE_NOISE_READER_RFC7748_GATE =
  let first=SPEC_ALL CANDIDATE_NOISE_READER_SHARED_SECRET in
  let point=`word(x25519_rfc7748_value raw peer):int256` in
  let half n=mk_icomb(mk_icomb(`word_subword:256 word->num#num->int128`,point),mk_pair(mk_small_numeral n,`128`)) in
  let gate=INST[`word_add ms (word 5120):int64`,`sp:int64`;`0xb06660`,`pc:num`;`adapter:int64`,`receiver:int64`;
    `state:int64`,`ck:int64`;`oldkey:int256`,`k:int256`;`noise_handshake_public_hash prior peer`,`ad:int256`;
    half 0,`lo:int128`;half 128,`hi:int128`] (SPEC_ALL CANDIDATE_NOISE_READER_DH_HKDF_INPUTS) in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o BETA_RULE o REWRITE_RULE
    [NOISE_WRITER_GATE_HALVES;NOISE_WRITER_RFC7748_ZERO;NOISE_DH_RFC7748_RECLAMP;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let split=GEN `s:armstate`(norm(REWRITE_RULE[noise_dh_lanes]
    (GSYM(SPECL[`word_add ms (word 5473):int64`;point;`s:armstate`]NOISE_DH_LANES)))) in
  let prefix=REWRITE_RULE[split](norm first) and suffix=norm gate in
  let before,e=dest_imp(concl prefix) and after,f=dest_imp(concl suffix) in
  let _,a=strip_comb e and _,b=strip_comb f in let s=`s:armstate` in
  let link=prove(mk_forall(s,mk_imp(mk_comb(el 2 a,s),mk_comb(el 1 b,s))),
    BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let guard=mk_conj(before,after) in let g1,g2=CONJ_PAIR(ASSUME guard) in
  let finish=MATCH_MP ENSURES_PRECONDITION_THM(CONJ link(MP suffix g2)) in
  let raw=GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ(MP prefix g1)finish))) in
  let th=norm(SPEC_ALL raw) in
  let initial,_=dest_imp(concl th) in
  let native t=let h,_=strip_comb t in is_const h && fst(dest_const h)="ensures" in
  let calls,others=partition native(conjuncts initial) in
  if length calls<>2 then failwith "expected the two reader fixed-base calls" else
  let safe=mk_conj(`aligned 16 (ms:int64)`,dalek_region_layout `[(ms:int64,5776)]` noise_writer_fixed_regions) in
  let terms=list_mk_conj(noise_writer_fixed_base_rule::safe::others) in
  let general,rest=CONJ_PAIR(ASSUME terms) in let bounds,more=CONJ_PAIR rest in
  let instance scalar=
    let sub=norm(SPECL[`ms:int64`;scalar;`word(0xb41bd0+208):int64`]general) in
    let sufficient=prove(mk_imp(safe,lhand(concl sub)),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST[(ASM_REWRITE_TAC[] THEN NO_TAC);(ALIGNED_WORD_TAC THEN NO_TAC);NONOVERLAPPING_TAC]) in
    MP sub(MP sufficient bounds) in
  let available=map instance [`dalek_clamped_scalar raw`;`word 0:int256`] @ CONJUNCTS more in
  let rec supply t=if is_conj t then let a,b=dest_conj t in CONJ(supply a)(supply b)
    else let h=find(fun th->aconv(concl th)t)available in EQ_MP(ALPHA(concl h)t)h in
  GEN_ALL(DISCH terms(MP th(supply initial)));;
