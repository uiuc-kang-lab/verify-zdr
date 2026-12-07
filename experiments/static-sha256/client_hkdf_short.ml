let CLIENT_HMAC_RESULT_WORD = prove
 (`!a s k m. read(memory :> bytes(a,32)) s = noise_hmac_sha256 k m <=>
             read(memory :> bytes256 a) s = word(noise_hmac_sha256 k m)`,
  REWRITE_TAC[HASH_TRANSCRIPT_READ_WORDS;GSYM VAL_EQ;VAL_WORD;DIMINDEX_256] THEN SIMP_TAC[MOD_LT;NOISE_HMAC_SHA256_BOUND]);;

let CLIENT_HKDF_FIRST_INPUT = prove
 (`!a s. read(memory :> bytes(a,1)) s = num_of_bytelist [word 1] <=>
         read(memory :> bytes8 a) s = word 1`,
  REWRITE_TAC[READ_MEMORY_BYTES_BYTES8;num_of_bytelist;GSYM VAL_EQ;ADD_CLAUSES;MULT_CLAUSES]);;

let client_hkdf_layout = new_definition
 `client_hkdf_layout ms receiver obj result ck data <=>
    aligned 16 ms /\ val ms+896<2 EXP 64 /\ val obj+105<2 EXP 64 /\
    PAIRWISE nonoverlapping [(ms,896);(obj,105);(result,64)] /\
    ALLPAIRS nonoverlapping [(ms,896);(obj,105);(result,64)]
     [(ck,32);(data,32);(receiver,64);(word 0x384cb4,272);(word 0x384dc4,292);(word 0x5139ac,12);(word 0x512e70,24);
      (word 0x51372c,164);(word 0x514eb4,36);(word 0x514dd8,220);(word 0x514ed8,492);
      (word 0x51a1fc,7880);(word 0x56c2f0,396);(word 0x56c480,128);(word 0x5f0ca0,72);
      (word 0x5f0cd0,8);(word 0x5f0cd8,8);(word 0x5f0ce0,8);(word 0x22e2e0,16);(word 0x22e2f0,16);(word 0x201710,16)]`;;

let CANDIDATE_CLIENT_HKDF_PAIR =
 let loc n=vsubst[mk_small_numeral n,`n:num`] `word_add ms(word n):int64` in let sp=loc 736
 and pc=`0x384cb4` and ret n=mk_comb(`word:num->int64`,mk_small_numeral(0x384cb4+n)) in
 let receiver=`receiver:int64` and result=`result:int64` and ck=`ck:int64` and data=`data:int64` and msg=`msg:byte list`
 and key=`key:int256` and fp=`fp:int64` and lr=`lr:int64` and x19=`x19:int64` and x20=`x20:int64` in
 let prk=`word(noise_hmac_sha256 key msg):int256` in
 let first=vsubst[prk,`prk:int256`] `noise_hmac_sha256 prk [word 1]` in
 let next=vsubst[first,`first:num`] `APPEND (bytelist_of_num 32 first) [word 2:byte]` in
 let hash dest addr inp k m n=INST[dest,`result:int64`;addr,`key:int64`;inp,`data:int64`;k,`k:int256`;m,`msg:byte list`;
   loc 864,`fp:int64`;ret n,`lr:int64`;receiver,`x19:int64`;result,`x20:int64`] (SPEC_ALL CANDIDATE_CLIENT_HMAC_SHORT) in
 let calls=[SPECL[pc;sp;result;receiver;ck;data;`word 32:int64`;fp;lr;x19;x20]CLIENT_HKDF_EXTRACT_CALL;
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
 let rules=[hval;client_hkdf_layout;client_hmac_layout;client_hmac_domain;client_initial_sha_domain;C_ARGUMENTS;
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
  `LENGTH msg=32 /\ client_hkdf_layout ms receiver obj result ck data
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word 0x384cb4) client_hkdf_mc /\ client_hmac_domain receiver obj s /\ read PC s=word 0x384cb4 /\
         read SP s=word_add sp(word 160) /\ C_ARGUMENTS [result;receiver;ck;data;word 32] s /\ read X29 s=fp /\ read X30 s=lr /\
         read X19 s=x19 /\ read X20 s=x20 /\ read(memory :> bytes256 ck) s=key /\ read(memory :> bytes(data,32)) s=num_of_bytelist msg)
    (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 160) /\ read X19 s=x19 /\ read X20 s=x20 /\ read X29 s=fp /\
         read(memory :> bytes256 result) s=word(FST(noise_hkdf_sha256 key msg)) /\
         read(memory :> bytes256(word_add result(word 32))) s=word(SND(noise_hkdf_sha256 key msg)) /\
         read(memory :> bytes256(word_add sp(word 12))) s=word 0 /\ read(memory :> bytes(word_add sp(word 48),33)) s=0)
    (MAYCHANGE [SP;X18;X19;X20;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(ms,896);memory :> bytes(obj,105);memory :> bytes(result,64)])`,
  REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x384cb4) client_hkdf_mc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC rules THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY(fun(i,t)->call ("s"^string_of_int i)t)(zip(1--9)calls) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
