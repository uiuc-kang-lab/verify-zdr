(* Both slices used by the Noise public-key transcript step contain 32 bytes.
   The second update fills the existing buffer and calls the real compressor. *)
let candidate_hash_pair_layout =
  let sized = INST [`word 32:int64`,`len:int64`] (SPEC_ALL candidate_hash_value_layout) in
  let body = subst [`(left:int64,32)`,`(left:int64,64)`] (rhs(concl sized)) in
  new_definition(mk_iff(`candidate_hash_pair_layout (ms:int64) (receiver:int64) (obj:int64)
       (out:int64) (left:int64) (right:int64):bool`,body));;

let CANDIDATE_HASH_PAIR_LAYOUT = prove
 (`!ms receiver obj out left right. candidate_hash_value_layout ms receiver obj out left right (word 32)
       ==> candidate_hash_pair_layout ms receiver obj out left right`,
  REPEAT GEN_TAC THEN REWRITE_TAC[candidate_hash_value_layout;candidate_hash_pair_layout;ALL;ALLPAIRS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let noise_handshake_public_hash = new_definition
 `noise_handshake_public_hash (prior:int256) (peer:int256):int256 =
    word(sha256_digest_num(sha256_message_state sha256_standard_iv
         (APPEND (bytelist_of_num 32 (val prior)) (bytelist_of_num 32 (val peer)))))`;;

let HASH_PUBLIC_BLOCK_VALUE = prove
 (`!prior:int256. !peer:int256. num_of_bytelist(APPEND (bytelist_of_num 32 (val prior)) (bytelist_of_num 32 (val peer))) =
                       val prior + 2 EXP 256 * val peer`,
  REWRITE_TAC[SHA256_BYTELIST_APPEND;LENGTH_BYTELIST_OF_NUM;NUM_OF_BYTELIST_OF_NUM;
    ARITH_RULE `256 EXP 32 = 2 EXP 256`] THEN SIMP_TAC[MOD_LT;VAL_BOUND_256]);;

let HASH_PUBLIC_DIGEST_WORD = prove
 (`!out s prior peer. read (memory :> bytes(out,32)) (s:armstate) =
      sha256_digest_num(sha256_message_state sha256_standard_iv
        (APPEND (bytelist_of_num 32 (val(prior:int256))) (bytelist_of_num 32 (val(peer:int256))))) <=>
      read (memory :> bytes256 out) s = noise_handshake_public_hash prior peer`,
  let bound = prove(`!v. sha256_digest_num v < 2 EXP 256`,
    REWRITE_TAC[FORALL_PAIR_THM;sha256_digest_num;VAL_BOUND_256]) in
  REWRITE_TAC[HASH_TRANSCRIPT_READ_WORDS;noise_handshake_public_hash;GSYM VAL_EQ;VAL_WORD;DIMINDEX_256] THEN
  SIMP_TAC[MOD_LT;bound]);;

let CANDIDATE_HASH_32_32_WORDS =
  let pc = `0xb0ec5c` and sp = `word_add ms (word 432):int64` in
  let local = `word_add ms (word 384):int64` and cs = `word_add ms (word 208):int64` in
  let saved = ["fp",`X29`;"x24",`X24`;"x23",`X23`;"x22",`X22`;"x21",`X21`;"x20",`X20`;"x19",`X19`] in
  let regs = [`fp:int64`;`lr:int64`;`x24:int64`;`x23:int64`;`x22:int64`;`x21:int64`;`x20:int64`;`x19:int64`] in
  let old = `val(prior:int256)` and next = `val(peer:int256)` in
  let msg = `APPEND (bytelist_of_num 32 (val(prior:int256))) (bytelist_of_num 32 (val(peer:int256)))` in
  let digest = mk_icomb(`sha256_digest_num`,mk_icomb(`sha256_message_state sha256_standard_iv`,msg)) in
  let initial = `sha256_chain sha256_standard_iv (val(peer:int256)) 0` in
  let target reg = mk_comb(`word:num->int64`,mk_small_numeral reg) in
  let first = SPECL [`0xb42750`;local;`obj:int64`;`left:int64`;`32`;`0`;`0`;old;initial;`word 0:int64`;target 0xb0eca4]
    CANDIDATE_SHA256_INPUT_APPEND_SHORT in
  let second = SPECL [`0xb42750`;local;cs;`obj:int64`;`right:int64`;`32`;`32`;old;next;`sha256_standard_iv`;
    `word 0:int64`;target 0xb0ecb4] CANDIDATE_SHA256_INPUT_PENDING in
  let finish = INST [msg,`prefix:byte list`;`1`,`k:num`;`[]:byte list`,`tail:byte list`;`sha256_standard_iv`,`iv:num->int32`]
    (SPEC_ALL CANDIDATE_HASH_RESULT_MESSAGE_NATIVE) in
  let ths = [
    SPECL ([pc;sp;`receiver:int64`;`obj:int64`;`out:int64`;`left:int64`;`word 32:int64`;`right:int64`;`word 32:int64`] @ regs)
      CANDIDATE_HASH_RESET_CALL;
    SPECL [`0xb4282c`;`obj:int64`;target 0xb0ec94;next] CANDIDATE_SHA256_RESET_STREAM_STATE;
    SPECL [pc;`obj:int64`;`left:int64`;`word 32:int64`] CANDIDATE_HASH_LEFT_CALL; first;
    SPECL [pc;`obj:int64`;`right:int64`;`word 32:int64`] CANDIDATE_HASH_RIGHT_CALL; second;
    SPECL [pc;sp;`obj:int64`] CANDIDATE_HASH_RESULT_CALL; finish;
    INST [pc,`pc:num`;sp,`sp:int64`;digest,`digest:num`] (SPEC_ALL CANDIDATE_HASH_RETURN_VALUE)] in
  let lengths = map fst [CANDIDATE_HASH_EXEC;SHA256_RESET_EXEC;SHA_INPUT_PREFIX_EXEC;SHA_RESULT_EXEC;
    CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;CANDIDATE_COMPRESS_EXEC] in
  let word_result = REWRITE_RULE[HASH_TRANSCRIPT_READ_WORDS] HASH_PUBLIC_DIGEST_WORD in
  let rules = [C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;candidate_hash_pair_layout;HASH_SHORT_STATIC_CODE;SHA_STREAM_CODE_IMAGE;
    SHA256_MEM_FIELDS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ALL;ALLPAIRS;APPEND_NIL;LENGTH;LENGTH_APPEND;LENGTH_BYTELIST_OF_NUM;
    num_of_bytelist;HASH_PUBLIC_BLOCK_VALUE;HASH_PUBLIC_DIGEST_WORD;word_result;HASH_TRANSCRIPT_READ_WORDS;READ_MEMORY_BYTES_TRIVIAL;
    VAL_EQ;VAL_EQ_0;ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0] @ lengths in
  let reduce = (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) in
  let norm th = REWRITE_RULE rules (CONV_RULE reduce (REWRITE_RULE rules th)) in
  let call i th = let rule=norm th in MP_TAC rule THEN
    (if is_imp(concl rule) then ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[VAL_BOUND_256;CONV_RULE NUM_REDUCE_CONV VAL_BOUND_256] THEN NO_TAC) ORELSE
        (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] else ALL_TAC) THEN
    ARM_BIGSTEP_TAC CANDIDATE_HASH_EXEC ("s"^string_of_int i) THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  prove
   (`!ms receiver obj out left right prior peer lr. candidate_hash_pair_layout ms receiver obj out left right
      ==> ensures arm
       (\s. candidate_hmac_value_domain receiver obj s /\ read PC s = word 0xb0ec5c /\
            read SP s = word_add ms (word 528) /\ C_ARGUMENTS [receiver;left;word 32;right;word 32] s /\
            read X8 s = out /\ read X30 s = lr /\ read (memory :> bytes256 left) s = prior /\
            read (memory :> bytes256 right) s = peer)
       (\s. candidate_hmac_value_domain receiver obj s /\ read PC s = lr /\
            read SP s = word_add ms (word 528) /\ read X30 s = lr /\
            read (memory :> bytes256 left) s = prior /\ read (memory :> bytes256 right) s = peer /\
            read (memory :> bytes256 out) s = noise_handshake_public_hash prior peer /\
            read (memory :> bytes256(word_add ms (word 432))) s = word 0)
       (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(word_add ms (word 432),96);memory :> bytes(out,32);
                   memory :> bytes(obj,105);memory :> bytes(ms,432)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC reduce THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c) saved THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb0ec5c) candidate_hash_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::lengths) THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY (fun (i,th)->call i th) (zip (1--9) ths) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
