(* Discharge both hash contracts at their actual call sites. The same
   receiver, linked instructions and read-only tables serve both digests. *)
let CANDIDATE_HMAC_SHA256_VALUE =
  let norm = CONV_RULE(DEPTH_CONV (NUM_ADD_CONV ORELSEC WORD_ADD_CONV)) o
             REWRITE_RULE[GSYM WORD_ADD_ASSOC] in
  let callee = norm(INST
    [`0xb0740c`,`pc:num`;`word_add ms (word 528):int64`,`sp:int64`;
     `word_add ms (word 432):int64`,`hs:int64`;`96`,`ns:num`;
     `obj:int64`,`hd:int64`;`105`,`nd:num`;`432`,`mn:num`;
     `candidate_hmac_value_domain receiver obj`,`H:armstate->bool`]
    (SPEC_ALL CANDIDATE_HMAC_CALLER_DIGEST)) in
  let guard = mk_conj(candidate_hmac_value_geometry,`val(len:int64) = LENGTH(msg:byte list)`) in
  let hash = INST [`n:int64`,`len:int64`;`dst:int64`,`out:int64`;`ret:int64`,`lr:int64`]
                  (SPEC_ALL CANDIDATE_HASH_MESSAGE) in
  let stable = MP (SPEC_ALL CANDIDATE_HMAC_VALUE_DOMAIN_STABLE) (ASSUME candidate_hmac_value_geometry) in
  let subframe = prove
    (`!H F C:A->A->bool. (!s t. H s /\ F s t ==> H t) ==> C subsumed F
                       ==> !s t. H s /\ C s t ==> H t`,
     REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  let apply_hash th =
    let _,pre,post,frame = match snd(strip_comb(concl th)) with
      [a;b;c;d] -> a,b,c,d | _ -> failwith "expected native hash ensures" in
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
     [REWRITE_TAC candidate_compress_abi THEN SUBSUMED_MAYCHANGE_TAC;
      MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN
      BETA_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[CANDIDATE_HMAC_HASH_VALUE_DOMAIN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
        CONJ_TAC THENL
         [REWRITE_TAC[CANDIDATE_HMAC_HASH_VALUE_DOMAIN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
          ACCEPT_TAC th]]] in
  GEN_ALL(prove(mk_imp(guard,snd(dest_imp(concl callee))),
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    STRIP_ASSUME_TAC(MP (SPEC_ALL CANDIDATE_HMAC_HASH_VALUE_LAYOUTS) (ASSUME candidate_hmac_value_geometry)) THEN
    MATCH_MP_TAC callee THEN CONJ_TAC THENL
     [MP_TAC(ASSUME candidate_hmac_value_geometry) THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
      CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE
       (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE
       (REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC));
      CONJ_TAC THENL
       [MATCH_MP_TAC (MATCH_MP subframe stable) THEN
        REWRITE_TAC(ETA_AX::candidate_compress_abi) THEN SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`left:int64`;`right:int64`;`n:int64`;`dst:int64`;`ret:int64`;
                             `lmsg:byte list`;`rmsg:byte list`] THEN
        DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN MP_TAC hash THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[LENGTH_BYTELIST_OF_NUM;WORD_REDUCE_CONV `val(word 32:int64)`];DISCH_THEN apply_hash;
          ASM_REWRITE_TAC[LENGTH_BYTELIST_OF_NUM;WORD_REDUCE_CONV `val(word 32:int64)`];DISCH_THEN apply_hash]]]));;
