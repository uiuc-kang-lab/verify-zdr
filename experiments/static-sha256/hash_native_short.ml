(* The Noise transcript adapter hashes two short messages. Only the 32 bytes
   of the first argument passed by the caller form part of its input. *)
let candidate_hash_short_domain = new_definition
 `candidate_hash_short_domain receiver obj left right lmsg rmsg s <=>
    candidate_hmac_value_domain receiver obj s /\
    read (memory :> bytes(left,32)) s = num_of_bytelist lmsg /\
    read (memory :> bytes(right,16)) s = num_of_bytelist rmsg`;;

let HASH_SHORT_BYTES_ENCODED = prove
 (`!p n s. num_of_bytelist(bytelist_of_num n (read (memory :> bytes(p,n)) (s:armstate))) =
           read (memory :> bytes(p,n)) s`,
  REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[MOD_LT;READ_BYTES_BOUND_ALT]);;

(* Project the static bindings from the general adapter domain by reading
   both witness values from the current memory. *)
let HASH_SHORT_STATIC_CODE =
  let n = EQT_ELIM(WORD_REDUCE_CONV `val(word 16:int64) = 16`) in
  let data k = vsubst[k,`k:num`] `bytelist_of_num k (read(memory :> bytes(word 0,k)) (s:armstate))` in
  let th = SPECL [`receiver:int64`;`obj:int64`;`word 0:int64`;`word 0:int64`;`word 16:int64`;
    data `64`;data `16`;`s:armstate`] CANDIDATE_HMAC_HASH_VALUE_DOMAIN in
  GEN_ALL(SYM(REWRITE_RULE[candidate_hash_value_domain;n;HASH_SHORT_BYTES_ENCODED] th));;

let CANDIDATE_HASH_SHORT_DOMAIN_STABLE =
  let size = EQT_ELIM(WORD_REDUCE_CONV `val(word 16:int64) = 16`) in
  let stable = SPECL [`ms:int64`;`receiver:int64`;`obj:int64`;`out:int64`;`left:int64`;`right:int64`;
      `word 16:int64`;`bytelist_of_num 64 (read (memory :> bytes(left,64)) (s:armstate))`;`rmsg:byte list`]
    CANDIDATE_HASH_VALUE_DOMAIN_STABLE in
  let keep = INST [`left:int64`,`p:int64`;`32`,`n:num`]
    (SPEC_ALL(candidate_hash_value_readonly `memory :> bytes(p:int64,n)` `n:num`)) in
  GEN_ALL(prove(vsubst[candidate_hash_value_frame,`frame:armstate->armstate->bool`]
   `candidate_hash_value_layout ms receiver obj out left right (word 16)
    ==> !s t. candidate_hash_short_domain receiver obj left right lmsg rmsg s /\ frame s t
               ==> candidate_hash_short_domain receiver obj left right lmsg rmsg t`,
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN
    REWRITE_TAC[candidate_hash_short_domain] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`s:armstate`;`t:armstate`] (MP stable (ASSUME(fst(dest_imp(concl stable)))))) THEN
    ASM_SIMP_TAC[CANDIDATE_HMAC_HASH_VALUE_DOMAIN;HASH_SHORT_BYTES_ENCODED;size] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC keep THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[candidate_hash_value_layout;ALL;ALLPAIRS] o
        check(fun h -> fst(strip_comb(concl h)) = `candidate_hash_value_layout`)) THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]));;

let CANDIDATE_HASH_32_16_RESTORES =
  let abi = [C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
             MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let sp = `word_add ms (word 432):int64` and pc = `0xb0ec5c` in
  let norm = CONV_RULE (DEPTH_CONV (NUM_ADD_CONV ORELSEC WORD_ADD_CONV)) o
             REWRITE_RULE[GSYM WORD_ADD_ASSOC;APPEND;APPEND_NIL;LENGTH;ADD_CLAUSES;num_of_bytelist;ARITH] in
  let at = vsubst [sp,`sp:int64`;pc,`pc:num`] in
  let dom = `candidate_hash_short_domain receiver obj left right lmsg rmsg` in
  let digest = `sha256_digest_num (sha256_message_state sha256_standard_iv (APPEND lmsg rmsg))` in
  let ctx = `sha256_state_at obj (sha256_chain sha256_standard_iv 0 0) s /\
             read (memory :> bytes64(word_add obj (word 32))) s = word 0` in
  let part p n = mk_conj(ctx,vsubst[p,`p:num`;n,`n:num`]
    `read (memory :> bytes8(word_add obj (word 104))) s = word p /\
     read (memory :> bytes(word_add obj (word 40),p)) s = n`) in
  let initial = part `0` `0` and first = part `32` `num_of_bytelist lmsg`
  and both = part `48` `num_of_bytelist (APPEND lmsg rmsg)` in
  let prepared = `read SP s = sp /\ read X23 s = obj /\ read X24 s = out /\
    read X22 s = left /\ read X21 s = word 32 /\ read X20 s = right /\ read X19 s = word 16 /\
    read (memory :> bytes64(word_add sp (word 32))) s = fp /\
    read (memory :> bytes64(word_add sp (word 40))) s = lr /\
    read (memory :> bytes64(word_add sp (word 48))) s = x24 /\
    read (memory :> bytes64(word_add sp (word 56))) s = x23 /\
    read (memory :> bytes64(word_add sp (word 64))) s = x22 /\
    read (memory :> bytes64(word_add sp (word 72))) s = x21 /\
    read (memory :> bytes64(word_add sp (word 80))) s = x20 /\
    read (memory :> bytes64(word_add sp (word 88))) s = x19` in
  let params = [dom,`D:armstate->bool`;digest,`digest:num`;candidate_hash_value_frame,`bigframe:armstate->armstate->bool`] in
  let mid extra = mk_abs(`s:armstate`,at (vsubst params (list_mk_conj [`(D:armstate->bool) s`;prepared;extra]))) in
  let vars = [`ms:int64`;`receiver:int64`;`obj:int64`;`out:int64`;`left:int64`;
              `right:int64`;
              `lmsg:byte list`;`rmsg:byte list`;`fp:int64`;`lr:int64`;
              `x24:int64`;`x23:int64`;`x22:int64`;`x21:int64`;`x20:int64`;`x19:int64`] in
  let proof = list_mk_forall (vars,at(vsubst params
   `candidate_hash_value_layout ms receiver obj out left right (word 16) /\ LENGTH (lmsg:byte list) = 32 /\ LENGTH (rmsg:byte list) = 16
      ==> ensures arm
       (\s. D s /\ read PC s = word pc /\ read SP s = word_add sp (word 96) /\
            C_ARGUMENTS [receiver;left;word 32;right;word 16] s /\ read X8 s = out /\
            read X29 s = fp /\ read X30 s = lr /\ read X24 s = x24 /\ read X23 s = x23 /\
            read X22 s = x22 /\ read X21 s = x21 /\ read X20 s = x20 /\ read X19 s = x19)
       (\s. D s /\ read PC s = lr /\ read SP s = word_add sp (word 96) /\
            read X29 s = fp /\ read X30 s = lr /\ read X24 s = x24 /\ read X23 s = x23 /\
            read X22 s = x22 /\ read X21 s = x21 /\ read X20 s = x20 /\ read X19 s = x19 /\
            read (memory :> bytes(out,32)) s = digest /\ read (memory :> bytes(sp,32)) s = 0) bigframe`)) in
  let simps = [READ_MEMORY_BYTES_TRIVIAL;candidate_hash_short_domain;HASH_SHORT_STATIC_CODE;SHA256_MEM_FIELDS;num_of_bytelist] @ abi in
  let simplify = REWRITE_TAC (GSYM WORD_ADD_ASSOC::simps) THEN CONV_TAC (DEPTH_CONV (NUM_ADD_CONV ORELSEC WORD_ADD_CONV)) in
  let geometry = REWRITE_TAC[ALL;ALLPAIRS] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE
     (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_SIMP_TAC[LENGTH_APPEND;GSYM LEFT_ADD_DISTRIB] THEN ASM_ARITH_TAC) in
  let carry th =
    let c = rand(concl th) in
    let below = prove(vsubst [c,`C:armstate->armstate->bool`;candidate_hash_value_frame,`bigframe:armstate->armstate->bool`]
        `(C:armstate->armstate->bool) subsumed bigframe`,REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC) in
    USE_THEN "stable" (fun stable ->
      let lifted = BETA_RULE(MATCH_MP CANDIDATE_DOMAIN_FRAME_RULE (CONJ stable (CONJ below th))) in
      MP_TAC (REWRITE_RULE simps lifted) THEN
      MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `s0:armstate` THEN STRIP_TAC;
        CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC THEN NO_TAC;ALL_TAC] THEN
        MAP_EVERY X_GEN_TAC [`s0:armstate`;`s1:armstate`] THEN
        REPEAT(DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
        REWRITE_TAC[MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
        CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN
        REPEAT GEN_TAC THEN ASSUMPTION_STATE_UPDATE_TAC THEN DISCH_THEN(K ALL_TAC)] THEN
      ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;LENGTH_APPEND;SHA256_BYTELIST_APPEND] THEN
      CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[ADD_CLAUSES;MULT_CLAUSES]) in
  let call th = let th = norm th in
    if is_imp(concl th) then MP_TAC th THEN ANTS_TAC THENL [geometry;DISCH_THEN carry]
    else carry th in
  let cut offset extra th = ENSURES_SEQUENCE_TAC offset (mid extra) THEN CONJ_TAC THENL
    [simplify THEN call th;ALL_TAC] in
  let ret56 = `word 0xb0ec94:int64` and ret72 = `word 0xb0eca4:int64`
  and ret88 = `word 0xb0ecb4:int64` in
  let short ptr n p old data lr = SPECL [`0xb42750`;`word_add ms (word 384):int64`;`obj:int64`;ptr;
      n;p;old;data;`sha256_chain sha256_standard_iv 0 0`;`word 0:int64`;lr] CANDIDATE_SHA256_INPUT_APPEND_SHORT in
  let regs = [`fp:int64`;`lr:int64`;`x24:int64`;`x23:int64`;`x22:int64`;`x21:int64`;`x20:int64`;`x19:int64`] in
  prove(proof,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `LENGTH (APPEND (lmsg:byte list) rmsg) = 48` ASSUME_TAC THENL [ASM_REWRITE_TAC[LENGTH_APPEND;ARITH];ALL_TAC] THEN
    MP_TAC(SPEC_ALL CANDIDATE_HASH_SHORT_DOMAIN_STABLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "stable") THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o CONV_RULE WORD_REDUCE_CONV o
      REWRITE_RULE[candidate_hash_value_layout;ALLPAIRS;ALL] o check (fun h -> is_comb(concl h) && fst(strip_comb(concl h)) = `candidate_hash_value_layout`)) THEN
    REWRITE_TAC abi THEN
    cut `0xb4282c` `read X0 s = obj /\ read X30 s = word 0xb0ec94`
      (SPECL ([pc;sp;`receiver:int64`;`obj:int64`;`out:int64`;`left:int64`;`word 32:int64`;
               `right:int64`;`word 16:int64`] @ regs) CANDIDATE_HASH_RESET_CALL) THEN
    cut `0xb0ec94` initial (SPECL [`0xb4282c`;`obj:int64`;ret56;`0`]
       CANDIDATE_SHA256_RESET_STREAM_STATE) THEN
    cut `0xb42750` (mk_conj(initial,`C_ARGUMENTS [obj;left;word 32] s /\ read X30 s = word 0xb0eca4`))
      (SPECL [pc;`obj:int64`;`left:int64`;`word 32:int64`] CANDIDATE_HASH_LEFT_CALL) THEN
    cut `0xb0eca4` first (short `left:int64` `32` `0` `0` `num_of_bytelist lmsg` ret72) THEN
    cut `0xb42750` (mk_conj(first,`C_ARGUMENTS [obj;right;word 16] s /\ read X30 s = word 0xb0ecb4`))
      (SPECL [pc;`obj:int64`;`right:int64`;`word 16:int64`] CANDIDATE_HASH_RIGHT_CALL) THEN
    cut `0xb0ecb4` both (short `right:int64` `16` `32` `num_of_bytelist lmsg` `num_of_bytelist rmsg` ret88) THEN
    cut `0xb42850` (mk_conj(both,`C_ARGUMENTS [obj;sp;word 32] s /\ read X30 s = word 0xb0eccc`))
      (SPECL [pc;sp;`obj:int64`] CANDIDATE_HASH_RESULT_CALL) THEN
    cut `0xb0eccc` (vsubst [digest,`d:num`] `read (memory :> bytes(sp,32)) s = d`)
      (INST [`[]:byte list`,`prefix:byte list`;`0`,`k:num`;
             `APPEND lmsg rmsg:byte list`,`tail:byte list`;
             `sha256_standard_iv`,`iv:num->int32`] (SPEC_ALL CANDIDATE_HASH_RESULT_MESSAGE_NATIVE)) THEN
    simplify THEN call (INST [pc,`pc:num`;sp,`sp:int64`;digest,`digest:num`] (SPEC_ALL CANDIDATE_HASH_RETURN_VALUE)));;

(* The restored integer registers and stack pointer are equal to their entry
   values, so callers can use the usual ABI frame independently of them. *)
let CANDIDATE_HASH_32_16_MESSAGE =
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
             MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let saved = ["fp",`X29`;"x24",`X24`;"x23",`X23`;"x22",`X22`;"x21",`X21`;"x20",`X20`;"x19",`X19`] in
  let hide p = let s,b = dest_abs p in
    let reads = map (fun (_,r) -> list_mk_icomb "read" [r;s]) saved in
    mk_abs(s,list_mk_conj (filter (fun t -> not (is_eq t && mem (lhs t) reads)) (conjuncts b))) in
  let th = SPEC_ALL CANDIDATE_HASH_32_16_RESTORES in
  let guard,g = dest_imp(concl th) in
  let op,args = strip_comb g in
  let [step;pre;post;frame] = args in
  let narrow = `MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(word_add ms (word 432),96);memory :> bytes(out,32);
                           memory :> bytes(obj,105);memory :> bytes(ms,432)]` in
  let goal = mk_imp(guard,list_mk_comb(op,[step;hide pre;hide post;narrow])) in
  GENL (filter (fun v -> vfree_in v goal) (fst(strip_forall(concl CANDIDATE_HASH_32_16_RESTORES))))
    (CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] (prove(goal,DISCH_TAC THEN REWRITE_TAC abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
      MAP_EVERY (fun (name,r) -> ENSURES_PRESERVED_TAC name r) saved THEN
      MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN
      BETA_TAC THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
       [REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC; ACCEPT_TAC(MP th (ASSUME guard))]))));;
