let CANDIDATE_SPLIT_SAVE_AND_EXTRACT = prove
 (`!pc sp result receiver ck k initiator lr.
    aligned 16 sp /\ nonoverlapping (sp,272) (word pc,600) /\ nonoverlapping (sp,272) (ck,32)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_split_mc /\
           read PC s = word pc /\ read SP s = word_add sp (word 272) /\
           C_ARGUMENTS [result;receiver;ck;word(bitval initiator)] s /\ read X30 s = lr /\ read (memory :> bytes256 ck) s = k)
      (\s. read PC s = word_sub (word pc) (word 284) /\ read SP s = sp /\ read X30 s = word(pc+72) /\
           read X19 s = ck /\ read X20 s = result /\ read X21 s = word(bitval initiator) /\
           read X24 s = word_add sp (word 32) /\ read (memory :> bytes64(word_add sp (word 200))) s = lr /\
           read X29 s = word_add sp (word 192) /\ read X22 s = receiver /\ read X23 s = sp /\ read X25 s = word 1 /\
           C_ARGUMENTS [word_add sp (word 76);receiver;ck;word 1;word 0] s /\
           read (memory :> bytes256 ck) s = k /\ read (memory :> bytes(word 1,0)) s = num_of_bytelist [])
      (MAYCHANGE [PC;SP;X0;X3;X4;X19;X20;X21;X22;X23;X24;X25;X29;X30] ,,
       MAYCHANGE [memory :> bytes(sp,272)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS;num_of_bytelist] THEN
  SUBGOAL_THEN `!s:armstate. read (memory :> bytes(word 1,0)) s = 0` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE;bytes]; ALL_TAC] THEN
  BOOL_CASES_TAC `initiator:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  ARM_SIM_TAC CANDIDATE_SPLIT_EXEC (1--18) THEN REWRITE_TAC[SPLIT_HMAC_BACK_BRANCH] THEN CONV_TAC WORD_RULE);;

(* Compose the three physical HMAC executions with the inlined Split caller.
   The entry to Split has a 272-byte frame above HMAC's 720-byte scratch. *)
let CANDIDATE_SPLIT_HKDF_CORE =
  let base = `0xb07528` and sp = `sp:int64` in
  let at n = subst [mk_small_numeral n,`i:num`] `word_add sp (word i):int64` in
  let prk = `word(noise_hmac_sha256 k []):int256` in
  let first = vsubst [prk,`prk:int256`] `word(noise_hmac_sha256 prk [word 1]):int256` in
  let sub = vsubst [prk,`prk:int256`;first,`first:int256`] in
  let cursor n = mk_small_numeral(0xb07528+n) in
  let calls =
    [at 76,`ck:int64`,`word 1:int64`,0,72,`k:int256`,`[]:byte list`;
     at 112,at 76,at 108,1,100,prk,`[word 1]:byte list`;
     at 32,at 76,at 144,33,140,prk,sub `APPEND (bytelist_of_num 32 (val(first:int256))) [word 2]`] in
  let bind (result,key,data,n,ret,k,msg) =
    [result,`result:int64`;key,`key:int64`;data,`data:int64`;mk_comb(`word:num->int64`,mk_small_numeral n),`len:int64`;
     mk_comb(`word:num->int64`,cursor ret),`lr:int64`;k,`k:int256`;msg,`msg:byte list`] in
  let local_sub = [sp,`caller:int64`;`272`,`size:num`] in
  let geometry = list_mk_conj (vsubst local_sub candidate_hkdf_caller_layout ::
    map (fun call -> vsubst (bind call) candidate_hmac_value_geometry) calls) in
  let local_frame = vsubst local_sub candidate_hkdf_caller_frame in
  let dom = `candidate_hkdf_hmac_domain receiver obj` in
  let protected = `candidate_hkdf_hmac_domain receiver obj s /\ read SP s = sp /\
      read X29 s = word_add sp (word 192) /\ read X22 s = receiver /\ read X23 s = sp /\ read X25 s = word 1 /\
      read X19 s = ck /\ read X20 s = out /\ read X21 s = word(bitval initiator) /\ read X24 s = word_add sp (word 32) /\
      read (memory :> bytes64(word_add sp (word 200))) s = lr` in
  let live extra = mk_abs(`s:armstate`,mk_conj(protected,sub extra)) in
  let abi = C_ARGUMENTS::candidate_compress_abi in
  let norm = CONV_RULE(DEPTH_CONV (NUM_RED_CONV ORELSEC WORD_RED_CONV)) in
  let one = CONV_RULE NUM_REDUCE_CONV (REWRITE_CONV[num_of_bytelist;VAL_WORD;DIMINDEX_8] `num_of_bytelist [word 1]`) in
  let val_hmac = prove(`!k m. val(word(noise_hmac_sha256 k m):int256) = noise_hmac_sha256 k m`,
    SIMP_TAC[VAL_WORD;DIMINDEX_256;MOD_LT;NOISE_HMAC_SHA256_BOUND]) in
  let eqnum = prove(`!a s. read (memory :> bytes(a,32)) (s:armstate) = val(read (memory :> bytes256 a) s)`,
    REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256] THEN CONV_TAC NUM_REDUCE_CONV) in
  let finish = ASM_REWRITE_TAC[one;READ_MEMORY_BYTES_BYTES8;val_hmac;CANDIDATE_HKDF_EXPAND2_NUMBER;
    num_of_bytelist;noise_hkdf_sha256;LET_DEF;LET_END_DEF;FST;SND] THEN
    TRY(CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) in
  let apply th =
    MP_TAC (REWRITE_RULE abi th) THEN ARM_ENSURES_SUBSUBLEMMA_TAC [CONJ (fst CANDIDATE_SPLIT_EXEC) TRUTH]
      "s0" "s1" THEN finish in
  let local th =
    let below = prove(vsubst [rand(concl th),`C:armstate->armstate->bool`;local_frame,`large:armstate->armstate->bool`]
      `(C:armstate->armstate->bool) subsumed large`,REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC) in
    USE_THEN "stable" (fun stable -> apply(BETA_RULE(MATCH_MP CANDIDATE_HMAC_STABLE_FRAME_RULE
      (CONJ stable (CONJ below th))))) in
  let site th args = MP_TAC(norm(SPECL (base::args) th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN local] in
  let hmac i = MP_TAC(norm(INST (bind (el i calls)) (SPEC_ALL CANDIDATE_HKDF_HMAC_NATIVE_CALL))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS;ALL;LENGTH;LENGTH_APPEND;LENGTH_BYTELIST_OF_NUM] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_THEN apply] in
  let join pc extra = ENSURES_SEQUENCE_TAC pc (live extra) THEN REWRITE_TAC[C_ARGUMENTS] THEN CONJ_TAC in
  let proposition = vsubst [geometry,`geometry:bool`;dom,`D:armstate->bool`]
   `geometry /\ word_add ms (word 720) = sp /\ aligned 16 sp /\ nonoverlapping (sp,272) (ck,32) /\
    nonoverlapping (ms,720) (sp,272) /\ nonoverlapping (obj,105) (sp,272) /\
    ALLPAIRS nonoverlapping [(ms,720);(sp,272);(obj,105)] [(word 0xb07528,600)]
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0xb07528) candidate_split_mc /\ read PC s = word 0xb07528 /\ D s /\
           read SP s = word_add sp (word 272) /\ C_ARGUMENTS [out;receiver;ck;word(bitval initiator)] s /\ read X30 s = lr /\
           read (memory :> bytes256 ck) s = k)
      (\s. D s /\ aligned_bytes_loaded s (word 0xb07528) candidate_split_mc /\
           read PC s = word 0xb075b4 /\ read SP s = sp /\ read X29 s = word_add sp (word 192) /\
           read X19 s = ck /\ read X20 s = out /\ read X21 s = word(bitval initiator) /\
           read X23 s = sp /\ read X24 s = word_add sp (word 32) /\
           read (memory :> bytes64(word_add sp (word 200))) s = lr /\
           read (memory :> bytes(word_add sp (word 112),32)) s = FST(noise_hkdf_sha256 k []) /\
           read (memory :> bytes(word_add sp (word 32),32)) s = SND(noise_hkdf_sha256 k []))
      (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sp,272);memory :> bytes(ms,720);memory :> bytes(obj,105)])` in
  let parameters = [`ms:int64`;`sp:int64`;`receiver:int64`;`ck:int64`;`out:int64`;
                    `obj:int64`;`initiator:bool`;`lr:int64`;`k:int256`] in
  prove(list_mk_forall(parameters,proposition),
    REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN RULE_ASSUM_TAC norm THEN
    MP_TAC(INST local_sub (SPEC_ALL CANDIDATE_HKDF_CALLER_DOMAIN_STABLE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS;ALL];DISCH_THEN(LABEL_TAC "stable")] THEN
    REWRITE_TAC abi THEN
    join `0xb0740c` `read X30 s = word 0xb07570 /\ C_ARGUMENTS [word_add sp (word 76);receiver;ck;word 1;word 0] s /\
      read (memory :> bytes256 ck) s = k /\ read (memory :> bytes(word 1,0)) s = 0` THENL
     [site CANDIDATE_SPLIT_SAVE_AND_EXTRACT [sp;`out:int64`;`receiver:int64`;`ck:int64`;`k:int256`;`initiator:bool`;`lr:int64`];ALL_TAC] THEN
    join (cursor 72) `read (memory :> bytes256(word_add sp (word 76))) s = prk` THENL [hmac 0;ALL_TAC] THEN
    join `0xb0740c` `read X30 s = word 0xb0758c /\
      C_ARGUMENTS [word_add sp (word 112);receiver;word_add sp (word 76);word_add sp (word 108);word 1] s /\
      read (memory :> bytes256(word_add sp (word 76))) s = prk /\ read (memory :> bytes8(word_add sp (word 108))) s = word 1` THENL
     [site CANDIDATE_SPLIT_EXPAND1_CALL [sp;`receiver:int64`;prk];ALL_TAC] THEN
    join (cursor 100) `read (memory :> bytes256(word_add sp (word 76))) s = prk /\
                        read (memory :> bytes256(word_add sp (word 112))) s = first` THENL [hmac 1;ALL_TAC] THEN
    join `0xb0740c` `read X30 s = word 0xb075b4 /\
      C_ARGUMENTS [word_add sp (word 32);receiver;word_add sp (word 76);word_add sp (word 144);word 33] s /\
      read (memory :> bytes256(word_add sp (word 76))) s = prk /\ read (memory :> bytes256(word_add sp (word 112))) s = first /\
      read (memory :> bytes(word_add sp (word 144),33)) s = val first + 2 EXP 256 * 2` THENL
     [site CANDIDATE_SPLIT_EXPAND2_CALL [sp;`receiver:int64`;prk;first];ALL_TAC] THEN
    hmac 2 THEN ASM_REWRITE_TAC[eqnum;val_hmac;noise_hkdf_sha256;LET_DEF;LET_END_DEF;FST;SND]);;

let candidate_hkdf_split_layout = new_definition
 (vsubst [candidate_hkdf_caller_regions,`regions:(int64#num)list`]
  `candidate_hkdf_split_layout (ms:int64) receiver obj ck <=>
    aligned 16 ms /\ val ms + 992 < 2 EXP 64 /\ val obj + 105 < 2 EXP 64 /\
    nonoverlapping (ms,992) (obj,105) /\ nonoverlapping (ms,992) (receiver,56) /\
    nonoverlapping (obj,105) (receiver,56) /\ nonoverlapping (ms,992) (ck,32) /\
    ALLPAIRS nonoverlapping [(ms,992);(obj,105)] (CONS (word 0xb07528,600) regions)`);;

let CANDIDATE_SPLIT_HKDF_NATIVE =
  let th = INST [`word_add ms (word 720):int64`,`sp:int64`] (SPEC_ALL CANDIDATE_SPLIT_HKDF_CORE) in
  GEN_ALL(prove(mk_imp(`candidate_hkdf_split_layout ms receiver obj ck`,snd(dest_imp(concl th))),
    REWRITE_TAC[candidate_hkdf_split_layout;ALLPAIRS;ALL] THEN STRIP_TAC THEN MATCH_MP_TAC th THEN
    REWRITE_TAC[ALLPAIRS;ALL;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    CONV_TAC (DEPTH_CONV (NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE
     (CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC) ORELSE
     (REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a+992<b /\ j<=992 ==> a+j<b`] THEN ASM_ARITH_TAC))));;
