(* A low-order peer reaches the actual zero-result exit without changing its
   caller's destination or the 64-byte Noise symmetric state. *)
let CANDIDATE_NOISE_WRITER_RFC7748_REJECT_RETURN =
  let prefix=SPEC_ALL CANDIDATE_NOISE_WRITER_RECORD_GATE in
  let sp=`word_add ms (word 5120):int64` in
  let last=SPECL[`0xb06eb8`;sp;`lr:int64`] CANDIDATE_WRITER_DH_REJECT in
  let rules=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let first=norm prefix and last=norm last in
  let g,e=dest_imp(concl first) and h,f=dest_imp(concl last) in
  let _,a=strip_comb e and _,b=strip_comb f in let s=`s:armstate` in
  let zero=`x25519_rfc7748_value raw peerkey=0` in
  let frame=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
    MAYCHANGE [memory :> bytes(ms,5520);memory :> bytes(obj,64);memory :> bytes(shaobj,105)]` in
  let writes=`[(ms:int64,5520);(obj,64);(shaobj,105)]` in
  let geometry=dalek_region_layout writes `[(dst:int64,48);(state,64)]` in
  let bytes=dalek_framed_read frame rules writes `memory :> bytes(p:int64,n)` `n:num` in
  let protected=vsubst[frame,`R:armstate->armstate->bool`] `!s t.
    (read(memory :> bytes(dst,48)) s=old_record /\ read(memory :> bytes(state,64)) s=old_state) /\ R s t ==>
     read(memory :> bytes(dst,48)) t=old_record /\ read(memory :> bytes(state,64)) t=old_state` in
  let stable=prove(mk_imp(geometry,protected),REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(INST[`dst:int64`,`p:int64`;`48`,`n:num`] bytes);
      MP_TAC(INST[`state:int64`,`p:int64`;`64`,`n:num`] bytes)] THEN
    ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN MESON_TAC[]) in
  let guard=list_mk_conj[g;h;zero;geometry] in
  let g1,gs=CONJ_PAIR(ASSUME guard) in let g2,gs=CONJ_PAIR gs in let z,sep=CONJ_PAIR gs in
  let connect=prove(mk_imp(zero,mk_forall(s,mk_imp(mk_comb(el 2 a,s),mk_comb(el 1 b,s)))),
    DISCH_TAC THEN BETA_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let tail=MATCH_MP ENSURES_PRECONDITION_THM(CONJ (MP connect z) (MP last g2)) in
  let both=MATCH_MP ENSURES_TRANS(CONJ (MP first g1) tail) in
  let below=prove(list_mk_icomb "subsumed"[rand(concl both);frame],REWRITE_TAC rules THEN SUBSUMED_MAYCHANGE_TAC) in
  let full=BETA_RULE(MATCH_MP ENSURES_FRAME_SUBSUMED(CONJ below both)) in
  let _,args=strip_comb(concl full) in
  let saved=`\s:armstate. read(memory :> bytes(dst,48)) s=old_record /\ read(memory :> bytes(state,64)) s=old_state` in
  let rule=BETA_RULE(ISPECL(args @ [saved]) ENSURES_FRAME_INVARIANT) in
  GEN_ALL(DISCH guard(MP rule(CONJ (MP stable sep) full)));;

(* The all-zero peer is rejected for every private scalar. *)
let CANDIDATE_NOISE_WRITER_ZERO_PEER_RETURN =
  let zero=CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[VAL_WORD_0]
    (SPECL[`raw:int256`;`word 0:int256`] NOISE_DH_ZERO_PEER)) in
  GEN_ALL(REWRITE_RULE[zero] (INST[`word 0:int256`,`peerkey:int256`]
    (SPEC_ALL CANDIDATE_NOISE_WRITER_RFC7748_REJECT_RETURN)));;
