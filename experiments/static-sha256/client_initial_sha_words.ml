(* The selected client receives its SHA object and its method table as two
   adjacent pointers. All seven native code images and constants remain live. *)
let client_initial_sha_domain = new_definition
 `client_initial_sha_domain receiver obj s <=>
    aligned_bytes_loaded s (word 0x51372c) client_initial_hash_mc /\
    aligned_bytes_loaded s (word 0x514eb4) client_sha256_reset_mc /\
    aligned_bytes_loaded s (word 0x514dd8) client_sha_input_mc /\
    aligned_bytes_loaded s (word 0x514ed8) client_sha_result_mc /\
    aligned_bytes_loaded s (word 0x51a1fc) candidate_compress_mc /\
    aligned_bytes_loaded s (word 0x56c2f0) candidate_memcpy_mc /\
    aligned_bytes_loaded s (word 0x56c480) candidate_memset_mc /\
    read(memory :> bytes128(word 0x22e2e0)) s=word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
    read(memory :> bytes128(word 0x22e2f0)) s=word 0x5be0cd191f83d9ab9b05688c510e527f /\
    read(memory :> bytes128(word 0x201710)) s=word 0xffffffe8fffffff0fffffff800000000 /\
    read(memory :> bytes64(word_add receiver(word 32))) s=obj /\
    read(memory :> bytes64(word_add receiver(word 40))) s=word 0x5f0ca0 /\
    read(memory :> bytes64(word 0x5f0cd0)) s=word 0x514eb4 /\
    read(memory :> bytes64(word 0x5f0cd8)) s=word 0x514dd8 /\
    read(memory :> bytes64(word 0x5f0ce0)) s=word 0x514ed8`;;

let client_initial_sha_layout = new_definition
 `client_initial_sha_layout ms receiver obj out left right <=>
    aligned 16 ms /\ val ms+544<2 EXP 64 /\ val obj+105<2 EXP 64 /\
    nonoverlapping(ms,544)(obj,105) /\ nonoverlapping(ms,544)(out,32) /\ nonoverlapping(obj,105)(out,32) /\
    ALLPAIRS nonoverlapping [(ms,544);(obj,105);(out,32)]
      [(left,32);(right,32);(receiver,48);(word 0x5f0ca0,72);(word 0x5f0cd0,8);(word 0x5f0cd8,8);(word 0x5f0ce0,8);
       (word 0x51372c,164);(word 0x514eb4,36);(word 0x514dd8,220);(word 0x514ed8,492);
       (word 0x51a1fc,7880);(word 0x56c2f0,188);(word 0x56c480,128);
       (word 0x22e2e0,16);(word 0x22e2f0,16);(word 0x201710,16)]`;;

let CANDIDATE_CLIENT_INITIAL_SHA_WORDS =
  let at n = mk_comb(`word:num->int64`,mk_small_numeral n) in
  let sp = `word_add ms (word 432):int64` and local = `word_add ms (word 384):int64`
  and cs = `word_add ms (word 208):int64` in
  let pc = `0x51372c` and table=at 0x5f0ca0 and reset=at 0x514eb4 and input=at 0x514dd8 and result=at 0x514ed8 in
  let ret n = at (0x51372c+n) in
  let saved = [19;20;21;22;23;24;25;26;29] in
  let reg n=mk_const("X"^string_of_int n,[]) and ghost n="save"^string_of_int n in
  let i=`i:num` in
  let bank=mk_abs(i,itlist (fun n rest->mk_cond(mk_eq(i,mk_small_numeral n),mk_var(ghost n,`:int64`),rest))
    saved `word 0:int64`) in
  let prior=`val(prior:int256)` and peer=`val(peer:int256)` in
  let msg=`APPEND (bytelist_of_num 32 (val(prior:int256))) (bytelist_of_num 32 (val(peer:int256)))` in
  let finish=INST [`0x514ed8`,`pc:num`;`word_add ms(word 176):int64`,`sp:int64`;`ms:int64`,`cs:int64`;
    sp,`out:int64`;ret 128,`lr:int64`;msg,`prefix:byte list`;`1`,`k:num`;`[]:byte list`,`tail:byte list`;
    `sha256_standard_iv`,`iv:num->int32`] (SPEC_ALL CLIENT_SHA256_RESULT_MESSAGE_ABI) in
  let first=SPECL [`0x514dd8`;local;`obj:int64`;`left:int64`;`32`;`0`;`0`;prior;
    `sha256_chain sha256_standard_iv (val(peer:int256)) 0`;`word 0:int64`;ret 84] CLIENT_SHA256_INPUT_APPEND_SHORT in
  let second=SPECL [`0x514dd8`;local;cs;`obj:int64`;`right:int64`;`32`;`32`;prior;peer;
    `sha256_standard_iv`;`word 0:int64`;ret 100] CLIENT_SHA256_INPUT_PENDING in
  let calls=[
    SPECL [pc;sp;`receiver:int64`;`obj:int64`;table;reset;`out:int64`;`left:int64`;`word 32:int64`;
          `right:int64`;`word 32:int64`;bank;`lr:int64`] CLIENT_INITIAL_HASH_RESET_CALL;
    SPECL [`0x514eb4`;`obj:int64`;ret 64;peer] CLIENT_SHA256_RESET_STREAM_STATE;
    SPECL [pc;`obj:int64`;table;input;`left:int64`;`word 32:int64`] CLIENT_INITIAL_HASH_LEFT_CALL;first;
    SPECL [pc;`obj:int64`;input;`right:int64`;`word 32:int64`] CLIENT_INITIAL_HASH_RIGHT_CALL;second;
    SPECL [pc;sp;`obj:int64`;table;result] CLIENT_INITIAL_HASH_RESULT_CALL;finish;
    SPECL [pc;sp;`out:int64`;bank;`lr:int64`;`noise_handshake_public_hash prior peer`] CLIENT_INITIAL_HASH_RETURN] in
  let lengths=map fst [CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;
     CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
  let rules=[C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;client_initial_sha_layout;client_initial_sha_domain;client_sha256_result_layout;
    client_initial_hash_bank;client_initial_hash_spills;SHA_STREAM_CODE_IMAGE;SHA256_MEM_FIELDS;GSYM WORD_ADD_ASSOC;
    GSYM WORD_ADD;ALL;ALLPAIRS;APPEND_NIL;LENGTH;LENGTH_APPEND;LENGTH_BYTELIST_OF_NUM;num_of_bytelist;
    HASH_PUBLIC_BLOCK_VALUE;HASH_PUBLIC_DIGEST_WORD;REWRITE_RULE[HASH_TRANSCRIPT_READ_WORDS] HASH_PUBLIC_DIGEST_WORD;
    HASH_TRANSCRIPT_READ_WORDS;READ_MEMORY_BYTES_TRIVIAL;VAL_EQ;VAL_EQ_0;ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0] @ lengths in
  let reduce=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
  let norm th=REWRITE_RULE rules (CONV_RULE reduce (REWRITE_RULE rules th)) in
  let call n th = let th=norm th in MP_TAC th THEN
    (if is_imp(concl th) then ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[VAL_BOUND_256;CONV_RULE NUM_REDUCE_CONV VAL_BOUND_256] THEN NO_TAC) ORELSE
       (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC);ALL_TAC]
     else ALL_TAC) THEN ARM_BIGSTEP_TAC CLIENT_INITIAL_HASH_EXEC ("s"^string_of_int n) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  prove
   (`!ms receiver obj out left right prior peer lr. client_initial_sha_layout ms receiver obj out left right
     ==> ensures arm
      (\s. client_initial_sha_domain receiver obj s /\ read PC s=word 0x51372c /\
           read SP s=word_add ms(word 544) /\ C_ARGUMENTS [receiver;left;word 32;right;word 32] s /\
           read X8 s=out /\ read X30 s=lr /\ read(memory :> bytes256 left) s=prior /\
           read(memory :> bytes256 right) s=peer)
      (\s. client_initial_sha_domain receiver obj s /\ read PC s=lr /\ read SP s=word_add ms(word 544) /\ read X30 s=lr /\
           read(memory :> bytes256 left) s=prior /\ read(memory :> bytes256 right) s=peer /\
           read(memory :> bytes256 out) s=noise_handshake_public_hash prior peer)
      (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(word_add ms(word 432),112);memory :> bytes(out,32);memory :> bytes(obj,105);
                  memory :> bytes(ms,432)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC reduce THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun n->ENSURES_PRESERVED_TAC (ghost n) (reg n)) saved THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x51372c) client_initial_hash_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::lengths) THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY (fun (n,th)->call n th) (zip(1--9) calls) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
