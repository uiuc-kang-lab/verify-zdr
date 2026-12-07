let OWNED_DIGEST_LAST_COPY_CALL = prove
 (`!pc sp src n. ensures arm
      (\s. aligned_bytes_loaded s (word pc) owned_digest_mc /\ read PC s=word(pc+124) /\
           read X22 s=sp /\ read X21 s=src /\ read X23 s=n /\ read X20 s=word 0)
      (\s. read PC s=word(pc+545808) /\ read X30 s=word(pc+140) /\
          C_ARGUMENTS [word_add sp(word 40);word_add src n;word 0] s)
      (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [events])`,
  REWRITE_TAC[C_ARGUMENTS] THEN REPEAT GEN_TAC THEN ARM_SIM_TAC OWNED_DIGEST_EXEC (1--4));;

let OWNED_DIGEST_EMPTY_COPY = prove
 (`!pc dst src lr. ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_memcpy_mc /\ read PC s=word pc /\
         C_ARGUMENTS [dst;src;word 0] s /\ read X30 s=lr)
    (\s. read PC s=lr)
    (MAYCHANGE [PC;X4;X5] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN ARM_SIM_TAC CANDIDATE_MEMCPY_EXEC (1--12));;

let owned_digest_images = new_definition
 `owned_digest_images s <=>
    aligned_bytes_loaded s (word 0xb07e10) owned_digest_mc /\
    aligned_bytes_loaded s (word 0xb4787c) candidate_compress_mc /\
    aligned_bytes_loaded s (word 0xb8d220) candidate_memcpy_mc /\
    aligned_bytes_loaded s (word 0xb8d3b0) candidate_memset_mc /\
    read(memory :> bytes128(word 0x202d18)) s=word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
    read(memory :> bytes128(word 0x202d28)) s=word 0x5be0cd191f83d9ab9b05688c510e527f`;;

let owned_digest_layout = new_definition
 `owned_digest_layout (cs:int64) (sp:int64) (src:int64) n (dst:int64) <=>
    aligned 16 cs /\ aligned 16 sp /\ word_add cs(word 176)=sp /\
    nonoverlapping(cs,176)(sp,352) /\ nonoverlapping(dst,32)(sp,352) /\
    ALLPAIRS nonoverlapping [(cs,176);(sp,352);(dst,32)]
      [(src,n);(word 0xb07e10,356);(word 0xb4787c,7880);(word 0xb8d220,188);
       (word 0xb8d3b0,128);(word 0x202d18,16);(word 0x202d28,16)]`;;

let OWNED_DIGEST_BLOCK_MESSAGE =
  let pc=`0xb07e10` and compress=`0xb4787c` and copy=`0xb8d220` and clear=`0xb8d3b0` in
  let obj=`word_add sp(word 112):int64` and padded=`word_add sp(word 152):int64`
  and length=`word_bytereverse(word(512*k):int64)` in
  let body=`num_of_bytelist msg` and first=`sha256_chain sha256_standard_iv (num_of_bytelist msg) k` in
  let word n=mk_comb(`word:num->int64`,mk_small_numeral n) in
  let ret n=word(0xb07e10+n) in
  let lastblock=`128+2 EXP 448*val(word_bytereverse(word(512*k):int64))` in
  let final=mk_comb(mk_comb(mk_comb(`sha256_chain`,mk_comb(`sha256_words`,first)),lastblock),`1`) in
  let calls=[
    SPECL [pc;`sp:int64`;`dst:int64`;`src:int64`;`k:num`;`lr:int64`] OWNED_DIGEST_ENTER_BLOCKS;
    SPECL [compress;`cs:int64`;`sp:int64`;`src:int64`;`k:num`;ret 124;`sha256_standard_iv`;body] CANDIDATE_SHA256_COMPRESS_BLOCKS;
    SPECL [pc;`sp:int64`;`src:int64`;`word(64*k):int64`] OWNED_DIGEST_LAST_COPY_CALL;
    SPECL [copy;`word_add sp(word 40):int64`;`word_add src(word(64*k)):int64`;ret 140] OWNED_DIGEST_EMPTY_COPY;
    SPECL [pc;`sp:int64`;`dst:int64`;`k:num`;first] OWNED_DIGEST_ZERO_MARK;
    SPECL [`63`;clear;`word_add sp(word 153):int64`;ret 240] CANDIDATE_MEMSET_BOUNDED_ZERO;
    SPECL [pc;`sp:int64`;length] OWNED_DIGEST_ZERO_LENGTH;
    SPECL [compress;`cs:int64`;obj;padded;`1`;ret 316;mk_comb(`sha256_words`,first);lastblock] CANDIDATE_SHA256_COMPRESS_BLOCKS;
    SPECL [pc;`sp:int64`;`dst:int64`;`lr:int64`;final] OWNED_DIGEST_RETURN] in
  let lengths=map fst [OWNED_DIGEST_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;CANDIDATE_COMPRESS_EXEC] in
  let rules=[owned_digest_images;owned_digest_layout;C_ARGUMENTS;ALLPAIRS;ALL;
    SHA_STREAM_CODE_IMAGE;SHA256_CHAIN_INITIAL_WORDS;SHA256_MEM_FIELDS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
    SPEC body (prove
      (`!n. sha256_chain sha256_standard_iv n 0 = sha256_chain sha256_standard_iv 0 0`,
       REWRITE_TAC[CONJUNCT1 sha256_chain]))] @ candidate_compress_abi @ lengths in
  let reduce=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
  let norm th=REWRITE_RULE rules (CONV_RULE reduce (REWRITE_RULE rules th)) in
  let call n th=let th=norm th in MP_TAC th THEN
    (if is_imp(concl th) then ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
       (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC);ALL_TAC] else ALL_TAC) THEN
    ARM_BIGSTEP_TAC OWNED_DIGEST_EXEC ("s"^string_of_int n) THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  prove
   (`!cs sp dst src k lr msg.
      0 < k /\ LENGTH msg=64*k /\ 64*k < 2 EXP 63 /\ owned_digest_layout cs sp src (64*k) dst
      ==> ensures arm
       (\s. owned_digest_images s /\ read PC s=word 0xb07e10 /\ read SP s=word_add sp(word 352) /\
            C_ARGUMENTS [dst;src;word(64*k)] s /\ read X30 s=lr /\
            read(memory :> bytes(src,64*k)) s=num_of_bytelist msg)
       (\s. read PC s=lr /\ read SP s=word_add sp(word 352) /\
            read(memory :> bytes(dst,32)) s=sha256_digest_num(sha256_message_state sha256_standard_iv msg))
       (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X28;X29;X30] ,,
        MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(cs,176);memory :> bytes(sp,352);memory :> bytes(dst,32)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC reduce THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SPECL [`msg:byte list`;`k:num`] OWNED_DIGEST_ALIGNED_MESSAGE] THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb07e10) owned_digest_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::lengths) THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY (fun (n,th)->call n th) (zip(1--9) calls) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;

(* This is the called routine's entire execution at the production byte count,
   returning directly to the load function's comparison code. *)
let OWNED_LOADER_PRODUCTION_RESULT =
  GENL [`cs:int64`;`sp:int64`;`dst:int64`;`src:int64`;`msg:byte list`]
    (CONV_RULE NUM_REDUCE_CONV
      (SPECL [`cs:int64`;`sp:int64`;`dst:int64`;`src:int64`;`18626560`;`word 0xb0bb8c:int64`;`msg:byte list`]
       OWNED_DIGEST_BLOCK_MESSAGE));;

let OWNED_LOADER_PRODUCTION_LAYOUT = prove
 (`owned_digest_layout (word 0x70000000) (word 0x700000b0) (word 0x10000000)
                       1192099840 (word 0x70010000)`,
  REWRITE_TAC[owned_digest_layout;ALLPAIRS;ALL;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN REWRITE_TAC[]);;
