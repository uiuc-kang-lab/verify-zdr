let CLIENT_SHARED_INPUT_HALVES = prove
 (`!p s (low:int128) (high:int128).
     read(memory :> bytes(p,32)) (s:armstate) =
          num_of_bytelist(bytelist_of_num 32 (val(word_join high low:int256))) <=>
     read(memory :> bytes128 p) s=low /\ read(memory :> bytes128(word_add p(word 16))) s=high`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM;ARITH_RULE `256 EXP 32=2 EXP 256`;GSYM DIMINDEX_256;VAL_MOD_REFL;
    CANDIDATE_HMAC_KEY_BYTES;CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT] THEN EQ_TAC THENL
     [DISCH_THEN(fun eq ->
        let half f = CONV_RULE (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) (BETA_RULE(AP_TERM f eq)) in
        ACCEPT_TAC(CONJ (half `\w:int256. word_subword w (0,128):int128`)
                        (half `\w:int256. word_subword w (128,128):int128`)));
      STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let CANDIDATE_CLIENT_WRITER_SHARED_RETURN =
 let loc n=vsubst[mk_small_numeral n,`n:num`] `word_add bs(word n):int64` in let sp=loc 1152 and pc=`0x3849a4` in
 let sl=`low:int128` and sh=`high:int128` and lr=`lr:int64` in
 let msg=`bytelist_of_num 32 (val(word_join (high:int128) (low:int128):int256))` in
 let run=INST[msg,`msg:byte list`] (SPEC_ALL CANDIDATE_CLIENT_WRITER_HKDF_RECORD) in
 let guard,e=dest_imp(concl run) in let h,params=strip_comb e in
 let x,b=dest_abs(el 1 params) in
 let s=`s:armstate` in let pred tm=mk_abs(s,tm) in
 let readreg r t= is_eq t && (let a,b=strip_comb(lhs t) in is_const a && fst(dest_const a)="read" && hd b=r) in
 let retained=filter(fun t->not(readreg `PC` t || readreg `X30` t ||
   is_comb t && let w,_=strip_comb t in is_const w && fst(dest_const w)="C_ARGUMENTS" ||
   is_eq t && is_comb(rhs t) && fst(strip_comb(rhs t))=`num_of_bytelist`)) (conjuncts(vsubst[s,x]b)) in
 let original=conjuncts b in if length retained+4<>length original then failwith "unexpected HKDF entry facts" else
 let arg=vsubst[sp,`sp:int64`] in
 let before=arg `read PC s=word(0x3849a4+104) /\
     read(memory :> bytes8(word_add sp(word 224))) s=(if present then word 1 else word 0) /\
     (present ==> read(memory :> bytes128(word_add sp(word 225))) s=low /\
                 read(memory :> bytes128(word_add sp(word 241))) s=high /\
                 read(memory :> bytes128(word 0x201920)) s=noise_dh_mask)` in
 let bad=arg `read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 368) /\ read X0 s=word 0 /\
              (if present then read(memory :> bytes512(word_add sp(word 48))) s=word 0
               else read(memory :> bytes256(word_add sp(word 48))) s=word 0)` in
 let p=`present:bool` and z=`low:int128=word 0 /\ high:int128=word 0` in
 let y,f=dest_abs(el 2 params) in let post=pred(mk_cond(mk_conj(p,mk_neg z),vsubst[s,y]f,bad)) in
 let goal=mk_imp(snd(dest_conj guard),list_mk_comb(h,[hd params;pred(list_mk_conj(retained @ [before]));post;el 3 params])) in
 let rules=[LENGTH_BYTELIST_OF_NUM;CLIENT_SHARED_INPUT_HALVES;client_writer_kdf_record_layout;client_writer_record_layout;client_writer_crypto_regions;client_hkdf_layout;
    client_hmac_domain;client_initial_sha_domain;client_seal_domain;client_snow_encrypt_return_code;SHA_STREAM_CODE_IMAGE;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ALL;ALLPAIRS;PAIRWISE;C_ARGUMENTS;SOME_FLAGS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
    MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS] @ map fst
   [CLIENT_HKDF_EXEC;CLIENT_HMAC_EXEC;CLIENT_WIPE_EXEC;CLIENT_CLEAR_BYTES_EXEC;CLIENT_NOISE_WRITER_EXEC;CLIENT_NOISE_DROP_EXEC;
    CLIENT_WRITER_SEAL_EXEC;CLIENT_SNOW_CIPHER_SET_EXEC;CLIENT_SNOW_ENCRYPT_EXEC;CLIENT_AEAD_DETACHED_ENCRYPT_EXEC;
    CANDIDATE_POLY_BLOCK_EXEC;POLY_PROC_EXEC;AEAD_POLY_FINALIZE_EXEC;CANDIDATE_POLY_FINAL_EXEC;CLIENT_AEAD_STREAM_START_EXEC;
    CANDIDATE_CHACHA_BULK_OUTPUT_EXEC;AEAD_STREAM_DROP_EXEC;CANDIDATE_CHACHA_SAVE_EXEC;CANDIDATE_POLY_KEY_EXEC;
    CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;CANDIDATE_COMPRESS_EXEC;
    CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
 let red=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
 let call facts i th=let q=REWRITE_RULE(facts@rules)(CONV_RULE red(REWRITE_RULE rules th)) in MP_TAC q THEN
   (if is_imp(concl q) then ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
      (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] else ALL_TAC) THEN
   ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC i THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 let init=REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC rules THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] in
 let finish=ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
 let none=SPECL[pc;sp]CLIENT_NOISE_WRITER_NONE and some=SPECL[pc;sp]CLIENT_NOISE_WRITER_SOME
 and load=SPECL[pc;sp;sl;sh]CLIENT_NOISE_WRITER_LOAD_SHARED and test=SPECL[pc;sp;sl;sh]CLIENT_NOISE_WRITER_ZERO_CHECK
 and absent=SPECL[pc;sp;lr]CLIENT_NOISE_WRITER_ABSENT_RETURN and zero=SPECL[pc;sp;lr]CLIENT_NOISE_WRITER_ZERO_RETURN
 and hk=SPECL[pc;sp;`receiver:int64`;`state:int64`]CLIENT_NOISE_WRITER_HKDF_CALL in
 GEN_ALL(prove(goal,ASM_CASES_TAC p THEN ASM_REWRITE_TAC[] THENL
  [ASM_CASES_TAC z THEN ASM_REWRITE_TAC[] THEN POP_ASSUM(fun fact->STRIP_ASSUME_TAC fact THEN init THEN
    call [] "s1" some THEN call [] "s2" load THEN call [fact] "s3" test THEN
    (if is_neg(concl fact) then call [] "s4" hk THEN call [] "s5" run else call [] "s4" zero) THEN finish);
   init THEN call [] "s1" none THEN call [] "s2" absent THEN finish]));;
