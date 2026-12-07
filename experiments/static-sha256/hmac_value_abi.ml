(* A caller may use the same receiver and linked routines for several HMACs. *)
let candidate_hkdf_hmac_domain = new_definition
 `candidate_hkdf_hmac_domain receiver obj s <=>
    candidate_hmac_value_domain receiver obj s /\
    aligned_bytes_loaded s (word 0xb0740c) candidate_hmac_mc /\
    aligned_bytes_loaded s (word 0xb4153c) clear_bytes_mc`;;

let CANDIDATE_HKDF_HMAC_DOMAIN_STABLE =
  let frame = vsubst candidate_hmac_value_stack candidate_hmac_aggregate_frame in
  let readonly = INST candidate_hmac_value_stack (SPEC_ALL
    (candidate_hmac_readonly `memory :> bytes(p:int64,n)` `n:num`)) in
  let keep address length =
    let th = INST [address,`p:int64`;length,`n:num`] readonly in
    MP_TAC th THEN ANTS_TAC THENL
     [REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] in
  let conclusion = vsubst [frame,`frame:armstate->armstate->bool`]
   `!s t. candidate_hkdf_hmac_domain receiver obj s /\ frame s t
          ==> candidate_hkdf_hmac_domain receiver obj t` in
  GEN_ALL(prove(mk_imp(candidate_hmac_value_geometry,conclusion),
    DISCH_TAC THEN MP_TAC(MP (SPEC_ALL CANDIDATE_HMAC_VALUE_DOMAIN_STABLE)
      (ASSUME candidate_hmac_value_geometry)) THEN
    POP_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ALL;ALLPAIRS]) THEN
    REWRITE_TAC[candidate_hkdf_hmac_domain;SHA_STREAM_CODE_IMAGE;fst CANDIDATE_HMAC_EXEC;fst CLEAR_BYTES_EXEC] THEN
    DISCH_THEN(LABEL_TAC "stable") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "stable" (fun th -> MATCH_MP_TAC (SPECL [`s:armstate`;`t:armstate`] th)) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];keep `word 0xb0740c:int64` `284`;
      ASM_REWRITE_TAC[];keep `word 0xb4153c:int64` `24`]));;

let CANDIDATE_HMAC_SHA256_VALUE_ABI =
  let detailed = SPEC_ALL CANDIDATE_HMAC_SHA256_VALUE in
  let frame = vsubst candidate_hmac_value_stack candidate_hmac_aggregate_frame in
  let saved = ["x19",`X19`;"x20",`X20`;"fp",`X29`] in
  let narrow = `MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(ms,720);memory :> bytes(obj,105);memory :> bytes(result,32)]` in
  let guard = fst(dest_imp(concl detailed)) in
  let old = MP detailed (ASSUME guard) in
  let stable = MP (SPEC_ALL CANDIDATE_HKDF_HMAC_DOMAIN_STABLE) (CONJUNCT1 (ASSUME guard)) in
  let below = prove(vsubst [rand(concl old),`C:armstate->armstate->bool`;frame,`large:armstate->armstate->bool`]
    `(C:armstate->armstate->bool) subsumed large`,REWRITE_TAC candidate_compress_abi THEN SUBSUMED_MAYCHANGE_TAC) in
  let carried = BETA_RULE(MATCH_MP CANDIDATE_HMAC_STABLE_FRAME_RULE (CONJ stable (CONJ below old))) in
  let head,terms = strip_comb(concl carried) in
  let step,pre,post,original = match terms with [a;b;c;d] -> a,b,c,d | _ -> failwith "expected HMAC ensures" in
  let forget_saved pred =
    let s,b = dest_abs pred in
    let reads = map (fun (_,r) -> list_mk_icomb "read" [r;s]) saved in
    mk_abs(s,list_mk_conj(filter (fun t -> not(is_eq t && mem(lhs t) reads)) (conjuncts b))) in
  let entry = `\s:armstate. candidate_hkdf_hmac_domain receiver obj s /\
          read PC s = word 0xb0740c /\ read SP s = word_add ms (word 720) /\
          C_ARGUMENTS [result;receiver;key;data;len] s /\ read X30 s = lr /\
          read (memory :> bytes(key,32)) s = val(k:int256) /\ read (memory :> bytes(data,val len)) s = num_of_bytelist msg` in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[step;entry;forget_saved post;narrow])),
    DISCH_TAC THEN REWRITE_TAC candidate_compress_abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun (name,r) -> ENSURES_PRESERVED_TAC name r) saved THEN
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN BETA_TAC THEN
    CONJ_TAC THENL [REWRITE_TAC[candidate_hkdf_hmac_domain] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC original THEN CONJ_TAC THENL
     [REWRITE_TAC candidate_compress_abi THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC carried]));;

(* The writer and split callers hold the chaining key and both derived
   keys as 32-byte words. This form keeps their ABI state between calls. *)
let CANDIDATE_HKDF_HMAC_NATIVE_CALL =
  let th = SPEC_ALL CANDIDATE_HMAC_SHA256_VALUE_ABI in
  let guard,execution = dest_imp(concl th) in
  let head,ts = strip_comb execution in
  let step,pre,post,frame = match ts with [a;b;c;d] -> a,b,c,d | _ -> failwith "expected HMAC ABI" in
  let entry = `\s:armstate. candidate_hkdf_hmac_domain receiver obj s /\
      read PC s = word 0xb0740c /\ read SP s = word_add ms (word 720) /\
      read X30 s = lr /\ C_ARGUMENTS [result;receiver;key;data;len] s /\
      read (memory :> bytes256 key) s = k /\
      read (memory :> bytes(data,val len)) s = num_of_bytelist msg` in
  let returned = `\s:armstate. candidate_hkdf_hmac_domain receiver obj s /\ read PC s = lr /\
      read (memory :> bytes256 result) s = word(noise_hmac_sha256 k msg)` in
  let narrow = `MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(result,32);memory :> bytes(ms,720);memory :> bytes(obj,105)]` in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[step;entry;returned;narrow])),
    DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN
    CONJ_TAC THENL [REWRITE_TAC candidate_compress_abi THEN SUBSUMED_MAYCHANGE_TAC;ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN
    BETA_TAC THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CANDIDATE_HMAC_KEY_BYTES];ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM CANDIDATE_HMAC_KEY_BYTES;VAL_WORD;DIMINDEX_256] THEN
      ASM_SIMP_TAC[MOD_LT;NOISE_HMAC_SHA256_BOUND];
      ACCEPT_TAC(MP th (ASSUME guard))]));;
