(* The second input consists of the 16-byte Poly1305 tag. The combined 48
   bytes stay in SHA-256's partial buffer until the linked result call. *)
let client_sha_tag_layout =
 let spec=PART_MATCH lhs client_initial_sha_layout `client_initial_sha_layout (ms:int64) (receiver:int64) (obj:int64) (out:int64) (left:int64) (right:int64)` in
 let small=subst[`(right:int64,16)`,`(right:int64,32)`] (rhs(concl spec)) in
 new_definition(mk_iff(`client_sha_tag_layout (ms:int64) (receiver:int64) (obj:int64) (out:int64) (left:int64) (right:int64):bool`,small));;

let CLIENT_TAG_BUFFER = prove
 (`!prior:int256. !tag:int128. num_of_bytelist(APPEND (bytelist_of_num 32 (val prior)) (bytelist_of_num 16 (val tag))) =
                       val prior + 2 EXP 256 * val tag`,
  REWRITE_TAC[SHA256_BYTELIST_APPEND;LENGTH_BYTELIST_OF_NUM;NUM_OF_BYTELIST_OF_NUM;
    ARITH_RULE `256 EXP 32 = 2 EXP 256`;ARITH_RULE `256 EXP 16 = 2 EXP 128`] THEN SIMP_TAC[MOD_LT;VAL_BOUND_256;VAL_BOUND_128]);;

let CLIENT_TAG_DIGEST = prove
 (`!out s prior tag. read (memory :> bytes(out,32)) (s:armstate) =
      sha256_digest_num(sha256_message_state sha256_standard_iv
        (APPEND (bytelist_of_num 32 (val(prior:int256))) (bytelist_of_num 16 (val(tag:int128))))) <=>
      read (memory :> bytes256 out) s = noise_handshake_transcript_hash prior tag`,
  let bound = prove(`!v. sha256_digest_num v < 2 EXP 256`,
    REWRITE_TAC[FORALL_PAIR_THM;sha256_digest_num;VAL_BOUND_256]) in
  REWRITE_TAC[HASH_TRANSCRIPT_READ_WORDS;noise_handshake_transcript_hash;GSYM VAL_EQ;VAL_WORD;DIMINDEX_256] THEN
  SIMP_TAC[MOD_LT;bound]);;

let CANDIDATE_CLIENT_SHA_TRANSCRIPT_TAG =
  let at n = mk_comb(`word:num->int64`,mk_small_numeral n) in
  let sp = `word_add ms (word 432):int64` and local = `word_add ms (word 384):int64`
   in
  let pc = `0x51372c` and table=at 0x5f0ca0 and reset=at 0x514eb4 and input=at 0x514dd8 and result=at 0x514ed8 in
  let ret n = at (0x51372c+n) in
  let saved = [19;20;21;22;23;24;25;26;29] in
  let reg n=mk_const("X"^string_of_int n,[]) and ghost n="save"^string_of_int n in
  let i=`i:num` in
  let bank=mk_abs(i,itlist (fun n rest->mk_cond(mk_eq(i,mk_small_numeral n),mk_var(ghost n,`:int64`),rest))
    saved `word 0:int64`) in
  let prior=`val(prior:int256)` and tag=`val(tag:int128)` in
  let msg=`APPEND (bytelist_of_num 32 (val(prior:int256))) (bytelist_of_num 16 (val(tag:int128)))` in
  let finish=INST [`0x514ed8`,`pc:num`;`word_add ms(word 176):int64`,`sp:int64`;`ms:int64`,`cs:int64`;
    sp,`out:int64`;ret 128,`lr:int64`;`[]:byte list`,`prefix:byte list`;`0`,`k:num`;msg,`tail:byte list`;
    `sha256_standard_iv`,`iv:num->int32`] (SPEC_ALL CLIENT_SHA256_RESULT_MESSAGE_ABI) in
  let first=SPECL [`0x514dd8`;local;`obj:int64`;`left:int64`;`32`;`0`;`0`;prior;
    `sha256_chain sha256_standard_iv 0 0`;`word 0:int64`;ret 84] CLIENT_SHA256_INPUT_APPEND_SHORT in
  let second=SPECL [`0x514dd8`;local;`obj:int64`;`right:int64`;`16`;`32`;prior;tag;
    `sha256_chain sha256_standard_iv 0 0`;`word 0:int64`;ret 100] CLIENT_SHA256_INPUT_APPEND_SHORT in
  let calls=[
    SPECL [pc;sp;`receiver:int64`;`obj:int64`;table;reset;`out:int64`;`left:int64`;`word 32:int64`;
          `right:int64`;`word 16:int64`;bank;`lr:int64`] CLIENT_INITIAL_HASH_RESET_CALL;
    SPECL [`0x514eb4`;`obj:int64`;ret 64;`0`] CLIENT_SHA256_RESET_STREAM_STATE;
    SPECL [pc;`obj:int64`;table;input;`left:int64`;`word 32:int64`] CLIENT_INITIAL_HASH_LEFT_CALL;first;
    SPECL [pc;`obj:int64`;input;`right:int64`;`word 16:int64`] CLIENT_INITIAL_HASH_RIGHT_CALL;second;
    SPECL [pc;sp;`obj:int64`;table;result] CLIENT_INITIAL_HASH_RESULT_CALL;finish;
    SPECL [pc;sp;`out:int64`;bank;`lr:int64`;`noise_handshake_transcript_hash prior tag`] CLIENT_INITIAL_HASH_RETURN] in
  let lengths=map fst [CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;
     CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
  let rules=[C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;client_sha_tag_layout;client_initial_sha_domain;client_sha256_result_layout;
    client_initial_hash_bank;client_initial_hash_spills;SHA_STREAM_CODE_IMAGE;SHA256_MEM_FIELDS;GSYM WORD_ADD_ASSOC;
    GSYM WORD_ADD;ALL;ALLPAIRS;APPEND;APPEND_NIL;LENGTH;LENGTH_APPEND;LENGTH_BYTELIST_OF_NUM;num_of_bytelist;
    CLIENT_TAG_BUFFER;CLIENT_TAG_DIGEST;REWRITE_RULE[HASH_TRANSCRIPT_READ_WORDS] CLIENT_TAG_DIGEST;
    HASH_TRANSCRIPT_READ_WORDS;READ_MEMORY_BYTES_TRIVIAL;VAL_EQ;VAL_EQ_0;ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0] @ lengths in
  let reduce=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
  let norm th=REWRITE_RULE rules (CONV_RULE reduce (REWRITE_RULE rules th)) in
  let call n th = let th=norm th in MP_TAC th THEN
    (if is_imp(concl th) then ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[VAL_BOUND_256;VAL_BOUND_128;CONV_RULE NUM_REDUCE_CONV VAL_BOUND_256;CONV_RULE NUM_REDUCE_CONV VAL_BOUND_128] THEN NO_TAC) ORELSE
       (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC);ALL_TAC]
     else ALL_TAC) THEN ARM_BIGSTEP_TAC CLIENT_INITIAL_HASH_EXEC ("s"^string_of_int n) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  prove
   (`!ms receiver obj out left right prior tag lr. client_sha_tag_layout ms receiver obj out left right
     ==> ensures arm
      (\s. client_initial_sha_domain receiver obj s /\ read PC s=word 0x51372c /\
           read SP s=word_add ms(word 544) /\ C_ARGUMENTS [receiver;left;word 32;right;word 16] s /\
           read X8 s=out /\ read X30 s=lr /\ read(memory :> bytes256 left) s=prior /\
           read(memory :> bytes128 right) s=tag)
      (\s. client_initial_sha_domain receiver obj s /\ read PC s=lr /\ read SP s=word_add ms(word 544) /\ read X30 s=lr /\
           read(memory :> bytes256 left) s=prior /\ read(memory :> bytes128 right) s=tag /\
           read(memory :> bytes256 out) s=noise_handshake_transcript_hash prior tag)
      (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(word_add ms(word 432),112);memory :> bytes(out,32);memory :> bytes(obj,105);
                  memory :> bytes(ms,432)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC reduce THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun n->ENSURES_PRESERVED_TAC (ghost n) (reg n)) saved THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x51372c) client_initial_hash_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::lengths) THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY (fun (n,th)->call n th) (zip(1--9) calls) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
