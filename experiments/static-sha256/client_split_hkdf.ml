(* The selected client passes the Rust empty-slice pointer 1 and length 0.
   Repeating ck in the existing layout imposes no readable data interval. *)
let CANDIDATE_CLIENT_SPLIT_HKDF =
 let loc n=vsubst[mk_small_numeral n,`n:num`] `word_add ms(word n):int64` in let sp=loc 736
 and pc=`0x384cb4` and ret n=mk_comb(`word:num->int64`,mk_small_numeral(0x384cb4+n)) in
 let receiver=`receiver:int64` and result=`result:int64` and ck=`ck:int64` and data=`word 1:int64` and msg=`[]:byte list`
 and key=`key:int256` and fp=`fp:int64` and lr=`lr:int64` and x19=`x19:int64` and x20=`x20:int64` in
 let prk=`word(noise_hmac_sha256 key []):int256` in
 let first=vsubst[prk,`prk:int256`] `noise_hmac_sha256 prk [word 1]` in
 let next=vsubst[first,`first:num`] `APPEND (bytelist_of_num 32 first) [word 2:byte]` in
 let hash dest addr inp k m n=INST[dest,`result:int64`;addr,`key:int64`;inp,`data:int64`;k,`k:int256`;m,`msg:byte list`;
   loc 864,`fp:int64`;ret n,`lr:int64`;receiver,`x19:int64`;result,`x20:int64`] (SPEC_ALL CANDIDATE_CLIENT_HMAC_SHORT) in
 let calls=[SPECL[pc;sp;result;receiver;ck;data;`word 0:int64`;fp;lr;x19;x20]CLIENT_HKDF_EXTRACT_CALL;
   hash (loc 748) ck data key msg 32;
   SPECL[pc;sp;receiver] CLIENT_HKDF_EXPAND1_CALL;
   hash (loc 832) (loc 748) (loc 780) prk `[word 1:byte]` 64;
   SPECL[pc;sp;receiver;result;mk_comb(`word:num->int256`,first)] CLIENT_HKDF_EXPAND2_CALL;
   hash `word_add result(word 32):int64` (loc 748) (loc 784) prk next 104;
   SPECL[pc;sp;receiver] CLIENT_HKDF_WIPE_EXPAND2_CALL;
   SPECL[loc 784;`33`;ret 120] CANDIDATE_CLIENT_WIPE_RETURN;
   SPECL[pc;sp;result;mk_comb(`word:num->int256`,first);x19;x20;fp;lr] CLIENT_HKDF_RETURN_WIPE] in
 let inner_number=GEN_ALL(SIMP_RULE[VAL_WORD;DIMINDEX_256;MOD_LT;NOISE_HMAC_SHA256_BOUND]
   (SPEC `word(noise_hmac_sha256 a b):int256` CANDIDATE_HKDF_EXPAND2_NUMBER)) in
 let hval=prove(`!k m. val(word(noise_hmac_sha256 k m):int256)=noise_hmac_sha256 k m`,
   SIMP_TAC[VAL_WORD;DIMINDEX_256;MOD_LT;NOISE_HMAC_SHA256_BOUND]) in
 let zero_range=prove(`!a:int64 n b. nonoverlapping(a,n)(b,0)`,SIMP_TAC[NONOVERLAPPING_TRIVIAL]) in
 let rules=[zero_range;READ_MEMORY_BYTES_TRIVIAL;CONJUNCT1 num_of_bytelist;hval;client_hkdf_layout;client_hmac_layout;client_hmac_domain;client_initial_sha_domain;C_ARGUMENTS;
   SHA_STREAM_CODE_IMAGE;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ALL;ALLPAIRS;PAIRWISE;LENGTH_BYTELIST_OF_NUM;LENGTH_APPEND;LENGTH;
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;
   CLIENT_HKDF_FIRST_INPUT;CLIENT_HMAC_RESULT_WORD;CANDIDATE_HMAC_KEY_BYTES;inner_number;CANDIDATE_HKDF_EXPAND2_BYTES;
   noise_hkdf_sha256;LET_DEF;LET_END_DEF;FST;SND;WORD_ADD_ASSOC_CONSTS] @ map fst [CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;
   CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;
   CLIENT_HMAC_EXEC;CLIENT_WIPE_EXEC;CLIENT_CLEAR_BYTES_EXEC;CLIENT_HKDF_EXEC] in
 let red=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
 let drule=ARITH_RULE `a+896<b /\ (j:num)<=896 ==> a+j<b` in
 let arith=ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN TRY ASM_ARITH_TAC in
 let call i t=let h=REWRITE_RULE rules(CONV_RULE red(REWRITE_RULE rules t)) in
   MP_TAC h THEN
   (if is_imp(concl h) then ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
      (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE (arith THEN NO_TAC) ORELSE
      (REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;drule] THEN ASM_ARITH_TAC));ALL_TAC] else ALL_TAC) THEN
   ARM_BIGSTEP_TAC CLIENT_HKDF_EXEC i THEN TRY(ASM_REWRITE_TAC[hval;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC red THEN ASM_REWRITE_TAC[hval] THEN CONV_TAC red THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) in
 GEN_ALL(prove(vsubst[sp,`sp:int64`]
  `client_hkdf_layout ms receiver obj result ck ck
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word 0x384cb4) client_hkdf_mc /\ client_hmac_domain receiver obj s /\ read PC s=word 0x384cb4 /\
         read SP s=word_add sp(word 160) /\ C_ARGUMENTS [result;receiver;ck;word 1;word 0] s /\ read X29 s=fp /\ read X30 s=lr /\
         read X19 s=x19 /\ read X20 s=x20 /\ read(memory :> bytes256 ck) s=key)
    (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 160) /\ read X19 s=x19 /\ read X20 s=x20 /\ read X29 s=fp /\
         read(memory :> bytes256 result) s=word(FST(noise_hkdf_sha256 key [])) /\
         read(memory :> bytes256(word_add result(word 32))) s=word(SND(noise_hkdf_sha256 key [])) /\
         read(memory :> bytes256(word_add sp(word 12))) s=word 0 /\ read(memory :> bytes(word_add sp(word 48),33)) s=0)
    (MAYCHANGE [SP;X18;X19;X20;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(ms,896);memory :> bytes(obj,105);memory :> bytes(result,64)])`,
  REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x384cb4) client_hkdf_mc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC rules THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY(fun(i,t)->call ("s"^string_of_int i)t)(zip(1--9)calls) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
