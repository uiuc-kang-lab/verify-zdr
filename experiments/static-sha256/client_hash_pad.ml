let client_hash_pad_layout =
 let spec=PART_MATCH lhs client_initial_sha_layout `client_initial_sha_layout (ms:int64) (receiver:int64) (obj:int64) (out:int64) (left:int64) (right:int64)` in
 let ranges=subst[`(left:int64,64)`,`(left:int64,32)`;`(right:int64,n:num)`,`(right:int64,32)`] (rhs(concl spec)) in
 new_definition(mk_iff(`client_hash_pad_layout (ms:int64) (receiver:int64) (obj:int64) (out:int64) (left:int64) (right:int64) (n:num):bool`,ranges));;

let CLIENT_PAD_DIGEST_WORD = prove
 (`!out s v. read(memory :> bytes(out,32)) (s:armstate)=sha256_digest_num v <=>
             read(memory :> bytes256 out) s=word(sha256_digest_num v)`,
  let bound=prove(`!v. sha256_digest_num v<2 EXP 256`,REWRITE_TAC[FORALL_PAIR_THM;sha256_digest_num;VAL_BOUND_256]) in
  REWRITE_TAC[HASH_TRANSCRIPT_READ_WORDS;GSYM VAL_EQ;VAL_WORD;DIMINDEX_256] THEN SIMP_TAC[MOD_LT;bound]);;

let CANDIDATE_CLIENT_HASH_PAD_SHORT =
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
  let lhsbytes=`num_of_bytelist(lmsg:byte list)` and rhsbytes=`num_of_bytelist(rmsg:byte list)` in
  let dig=`word(sha256_digest_num(sha256_message_state sha256_standard_iv (APPEND lmsg rmsg))):int256` in
  let finish=INST [`0x514ed8`,`pc:num`;`word_add ms(word 176):int64`,`sp:int64`;`ms:int64`,`cs:int64`;
    sp,`out:int64`;ret 128,`lr:int64`;`lmsg:byte list`,`prefix:byte list`;`1`,`k:num`;`rmsg:byte list`,`tail:byte list`;
    `sha256_standard_iv`,`iv:num->int32`] (SPEC_ALL CLIENT_SHA256_RESULT_MESSAGE_ABI) in
  let first=SPECL [`0x514dd8`;local;cs;`obj:int64`;`left:int64`;`0`;`64`;`0`;lhsbytes;
    `sha256_standard_iv`;`word 0:int64`;ret 84] CLIENT_SHA256_INPUT_PENDING in
  let second=SPECL [`0x514dd8`;local;`obj:int64`;`right:int64`;`LENGTH(rmsg:byte list)`;`0`;`0`;rhsbytes;
    `sha256_chain sha256_standard_iv (num_of_bytelist(lmsg:byte list)) 1`;`word 1:int64`;ret 100] CLIENT_SHA256_INPUT_APPEND_SHORT in
  let calls=[
    SPECL [pc;sp;`receiver:int64`;`obj:int64`;table;reset;`out:int64`;`left:int64`;`word 64:int64`;
          `right:int64`;`word(LENGTH(rmsg:byte list)):int64`;bank;`lr:int64`] CLIENT_INITIAL_HASH_RESET_CALL;
    SPECL [`0x514eb4`;`obj:int64`;ret 64;lhsbytes] CLIENT_SHA256_RESET_STREAM_STATE;
    SPECL [pc;`obj:int64`;table;input;`left:int64`;`word 64:int64`] CLIENT_INITIAL_HASH_LEFT_CALL;first;
    SPECL [pc;`obj:int64`;input;`right:int64`;`word(LENGTH(rmsg:byte list)):int64`] CLIENT_INITIAL_HASH_RIGHT_CALL;second;
    SPECL [pc;sp;`obj:int64`;table;result] CLIENT_INITIAL_HASH_RESULT_CALL;finish;
    SPECL [pc;sp;`out:int64`;bank;`lr:int64`;dig] CLIENT_INITIAL_HASH_RETURN] in
  let lengths=map fst [CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;
     CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
  let rules=[C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;client_hash_pad_layout;client_initial_sha_domain;client_sha256_result_layout;
    client_initial_hash_bank;client_initial_hash_spills;SHA_STREAM_CODE_IMAGE;SHA256_MEM_FIELDS;GSYM WORD_ADD_ASSOC;
    GSYM WORD_ADD;ALL;ALLPAIRS;APPEND_NIL;LENGTH;LENGTH_APPEND;LENGTH_BYTELIST_OF_NUM;num_of_bytelist;
    CLIENT_PAD_DIGEST_WORD;READ_MEMORY_BYTES_TRIVIAL;VAL_EQ;VAL_EQ_0;ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0] @ lengths in
  let reduce=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
  let norm th=REWRITE_RULE rules (CONV_RULE reduce (REWRITE_RULE rules th)) in
  let call n th = let th=norm th in MP_TAC th THEN
    (if is_imp(concl th) then ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[VAL_BOUND_256;CONV_RULE NUM_REDUCE_CONV VAL_BOUND_256;NUM_OF_BYTELIST_BOUND] THEN NO_TAC) ORELSE
       (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC);ALL_TAC]
     else ALL_TAC) THEN ARM_BIGSTEP_TAC CLIENT_INITIAL_HASH_EXEC ("s"^string_of_int n) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  prove
   (`!ms receiver obj out left right lmsg rmsg lr. LENGTH lmsg=64 /\ LENGTH rmsg<64 /\ client_hash_pad_layout ms receiver obj out left right (LENGTH rmsg)
     ==> ensures arm
      (\s. client_initial_sha_domain receiver obj s /\ read PC s=word 0x51372c /\
           read SP s=word_add ms(word 544) /\ C_ARGUMENTS [receiver;left;word 64;right;word(LENGTH rmsg)] s /\
           read X8 s=out /\ read X30 s=lr /\ read(memory :> bytes(left,64)) s=num_of_bytelist lmsg /\
           read(memory :> bytes(right,LENGTH rmsg)) s=num_of_bytelist rmsg)
      (\s. client_initial_sha_domain receiver obj s /\ read PC s=lr /\ read SP s=word_add ms(word 544) /\ read X30 s=lr /\
           read(memory :> bytes(left,64)) s=num_of_bytelist lmsg /\ read(memory :> bytes(right,LENGTH rmsg)) s=num_of_bytelist rmsg /\
           read(memory :> bytes256 out) s=word(sha256_digest_num(sha256_message_state sha256_standard_iv(APPEND lmsg rmsg))))
      (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(word_add ms(word 432),112);memory :> bytes(out,32);memory :> bytes(obj,105);
                  memory :> bytes(ms,432)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC reduce THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun n->ENSURES_PRESERVED_TAC (ghost n) (reg n)) saved THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x51372c) client_initial_hash_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::lengths) THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY (fun (n,th)->call n th) (zip(1--9) calls) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
