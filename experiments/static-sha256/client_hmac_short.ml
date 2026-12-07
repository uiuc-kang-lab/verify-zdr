let client_hmac_domain = new_definition
 `client_hmac_domain receiver obj s <=>
    client_initial_sha_domain receiver obj s /\
    aligned_bytes_loaded s (word 0x384dc4) client_hmac_mc /\
    aligned_bytes_loaded s (word 0x5139ac) client_wipe_mc /\
    aligned_bytes_loaded s (word 0x512e70) client_clear_bytes_mc`;;

let client_hmac_layout = new_definition
 `client_hmac_layout ms receiver obj result key data n <=>
    aligned 16 ms /\ val ms+736<2 EXP 64 /\ val obj+105<2 EXP 64 /\
    val(word_add ms(word 544):int64)+64<2 EXP 64 /\ val(word_add ms(word 608):int64)+64<2 EXP 64 /\
    PAIRWISE nonoverlapping [(ms,736);(obj,105);(result,32)] /\
    ALLPAIRS nonoverlapping [(ms,736);(obj,105);(result,32)]
      [(key,32);(data,n);(receiver,64);(word 0x384dc4,292);(word 0x5139ac,12);(word 0x512e70,24);
       (word 0x51372c,164);(word 0x514eb4,36);(word 0x514dd8,220);(word 0x514ed8,492);
       (word 0x51a1fc,7880);(word 0x56c2f0,396);(word 0x56c480,128);(word 0x5f0ca0,72);(word 0x5f0cd0,8);(word 0x5f0cd8,8);(word 0x5f0ce0,8);
       (word 0x22e2e0,16);(word 0x22e2f0,16);(word 0x201710,16)]`;;

let CANDIDATE_CLIENT_HMAC_SHORT =
 let loc n=vsubst[mk_small_numeral n,`n:num`] `word_add ms(word n):int64` in
 let sp=loc 544 and pc=`0x384dc4` and ret n=mk_comb(`word:num->int64`,mk_small_numeral(0x384dc4+n)) in
 let receiver=`receiver:int64` and result=`result:int64` and obj=`obj:int64` and ms=`ms:int64` and data=`data:int64`
 and key=`key:int64` and k=`k:int256` and msg=`msg:byte list` and fp=`fp:int64` and lr=`lr:int64` and x19=`x19:int64` and x20=`x20:int64` in
 let pad b=vsubst[b,`b:byte`] `bytelist_of_num 64 (candidate_hmac_pad k (b:byte))` in
 let ip=pad `word 0x36:byte` and op=pad `word 0x5c:byte` in
 let inner=vsubst[ip,`ip:byte list`] `sha256_digest_num(sha256_message_state sha256_standard_iv(APPEND ip msg))` in
 let sbytes=mk_comb(mk_comb(`bytelist_of_num`,`32`),inner) in
 let hash out left right lmsg rmsg n=SPECL[ms;receiver;obj;out;left;right;lmsg;rmsg;ret n] CANDIDATE_CLIENT_HASH_PAD_SHORT in
 let calls=[
    SPECL[pc;sp;result;receiver;key;data;`word(LENGTH(msg:byte list)):int64`;fp;lr;x19;x20;k]CLIENT_HMAC_FIRST_HASH_PAD_VALUES;
    hash (loc 672) sp data ip msg 88;
    SPECL[pc;sp;result;receiver;k;inner]CLIENT_HMAC_SECOND_HASH_PAD_VALUES;
    hash result (loc 608) (loc 672) op sbytes 116;
    SPECL[pc;sp;receiver]CLIENT_HMAC_IPAD_WIPE_CALL;
    SPECL[sp;`64`;ret 132] CANDIDATE_CLIENT_WIPE_RETURN;
    SPECL[pc;sp;receiver]CLIENT_HMAC_OPAD_WIPE_CALL;
    SPECL[loc 608;`64`;ret 148] CANDIDATE_CLIENT_WIPE_RETURN;
    SPECL[pc;sp;fp;lr;x19;x20] CLIENT_HMAC_RETURN] in
 let rules=[client_hmac_layout;client_hmac_domain;client_initial_sha_domain;client_hash_pad_layout;
   SHA_STREAM_CODE_IMAGE;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ALL;ALLPAIRS;PAIRWISE;LENGTH_BYTELIST_OF_NUM;
   C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;
   CANDIDATE_HMAC_PAD_ROUNDTRIP;SHA256_DIGEST_ROUNDTRIP;GSYM CLIENT_PAD_DIGEST_WORD;
   noise_hmac_sha256;LET_DEF;LET_END_DEF] @ map fst [CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;
   CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;
   CLIENT_HMAC_EXEC;CLIENT_WIPE_EXEC;CLIENT_CLEAR_BYTES_EXEC] in
 let red=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
 let call i t=let h=REWRITE_RULE rules(CONV_RULE red(REWRITE_RULE rules t)) in MP_TAC h THEN
   (if is_imp(concl h) then ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
     (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE
     ASM_ARITH_TAC);ALL_TAC] else ALL_TAC) THEN
   ARM_BIGSTEP_TAC CLIENT_HMAC_EXEC i THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 GEN_ALL(prove(vsubst[sp,`sp:int64`]
  `LENGTH msg<64 /\ client_hmac_layout ms receiver obj result key data (LENGTH msg)
   ==> ensures arm
    (\s. client_hmac_domain receiver obj s /\ read PC s=word 0x384dc4 /\ read SP s=word_add sp(word 192) /\
         C_ARGUMENTS [result;receiver;key;data;word(LENGTH msg)] s /\ read X29 s=fp /\ read X30 s=lr /\
         read X19 s=x19 /\ read X20 s=x20 /\ read(memory :> bytes(key,32)) s=val k /\
         read(memory :> bytes(data,LENGTH msg)) s=num_of_bytelist msg)
    (\s. client_hmac_domain receiver obj s /\ read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 192) /\
         read X19 s=x19 /\ read X20 s=x20 /\ read X29 s=fp /\ read(memory :> bytes(result,32)) s=noise_hmac_sha256 k msg /\
         read(memory :> bytes(sp,64)) s=0 /\ read(memory :> bytes(word_add sp(word 64),64)) s=0 /\
         read(memory :> bytes256(word_add sp(word 128))) s=word 0)
    (MAYCHANGE [SP;X18;X19;X20;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(ms,736);memory :> bytes(obj,105);memory :> bytes(result,32)])`,
  REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x384dc4) client_hmac_mc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC rules THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY(fun (i,t)->call ("s"^string_of_int i) t)(zip(1--9)calls) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
