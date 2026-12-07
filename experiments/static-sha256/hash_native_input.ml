(* The adapter feeds one 64-byte pad and then the message. Each native input
   starts at a block boundary. Keep both calls in the same byte-list model. *)
let SHA256_INPUT_AT_BOUNDARY = prove
 (`!iv prefix blocks tail k q.
    LENGTH prefix = 64*k /\ LENGTH blocks = 64*q /\ LENGTH tail < 64
    ==> sha256_chain (sha256_words (sha256_chain iv (num_of_bytelist prefix) k))
          (num_of_bytelist (APPEND blocks tail) MOD 2 EXP (8*(64*q))) q =
        sha256_chain iv (num_of_bytelist (APPEND prefix blocks)) (k+q)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `8*(64*q)=512*q`;SHA256_CHAIN_LOW_BYTES;LE_REFL;
               SHA256_CHAIN_APPEND;SHA256_STREAM_PREFIX]);;

let CANDIDATE_HASH_INPUT_MESSAGE_NATIVE =
  let at = CONV_RULE (DEPTH_CONV (NUM_ADD_CONV ORELSEC WORD_ADD_CONV)) o
           REWRITE_RULE[GSYM WORD_ADD_ASSOC] in
  let call = at (INST [`0xb42750`,`pc:num`;`word_add ms (word 384):int64`,`sp:int64`;
    `word_add ms (word 208):int64`,`cs:int64`;`word k:int64`,`counter:int64`;
    `num_of_bytelist(APPEND blocks tail)`,`input:num`;
    `sha256_words(sha256_chain iv (num_of_bytelist prefix) k)`,`iv:num->int32`]
    (SPEC_ALL CANDIDATE_SHA256_INPUT_EMPTY_CORRECT)) in
  prove
   (`!ms obj src len lr iv prefix blocks tail k q.
      aligned 16 ms /\ val ms + 528 < 2 EXP 64 /\ val obj + 105 < 2 EXP 64 /\
      val len < 2 EXP 63 /\ nonoverlapping (ms,528) (obj,105) /\
      ALLPAIRS nonoverlapping [(ms,528);(obj,105)]
        [(src,val len);(word 0xb42750,220);(word 0xb4787c,7880);(word 0xb8d220,188)] /\
      LENGTH prefix = 64*k /\ LENGTH blocks = 64*q /\ LENGTH tail < 64 /\
      LENGTH (APPEND blocks tail) = val len
      ==> ensures arm
        (\s. aligned_bytes_loaded s (word 0xb42750) sha_input_mc /\ read PC s = word 0xb42750 /\
             aligned_bytes_loaded s (word 0xb4787c) candidate_compress_mc /\
             aligned_bytes_loaded s (word 0xb8d220) candidate_memcpy_mc /\
             read SP s = word_add ms (word 432) /\ read X30 s = lr /\ C_ARGUMENTS [obj;src;len] s /\
             sha256_state_at obj (sha256_chain iv (num_of_bytelist prefix) k) s /\
             read (memory :> bytes64(word_add obj (word 32))) s = word k /\
             read (memory :> bytes8(word_add obj (word 104))) s = word 0 /\
             read (memory :> bytes(src,val len)) s = num_of_bytelist(APPEND blocks tail))
        (\s. read PC s = lr /\ read SP s = word_add ms (word 432) /\
             sha256_state_at obj (sha256_chain iv (num_of_bytelist (APPEND prefix blocks)) (k+q)) s /\
             read (memory :> bytes64(word_add obj (word 32))) s = word(k+q) /\
             read (memory :> bytes8(word_add obj (word 104))) s = word(LENGTH tail) /\
             read (memory :> bytes(word_add obj (word 40),LENGTH tail)) s = num_of_bytelist tail)
        (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(ms,432)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
    MP_TAC (SPECL [`blocks:byte list`;`tail:byte list`;`q:num`] SHA256_STREAM_PARTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC call THEN ANTS_TAC THENL
     [REWRITE_TAC[ALLPAIRS;ALL] THEN REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE
       (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC);
      ASM_SIMP_TAC[SHA256_CHAIN_INITIAL_WORDS;SHA256_INPUT_AT_BOUNDARY;GSYM WORD_ADD;
                   ARITH_RULE `8*(64*q)=512*q`] THEN
      DISCH_THEN(fun th -> MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(rand(concl th)) THEN
        CONJ_TAC THENL [REWRITE_TAC candidate_compress_abi THEN SUBSUMED_MAYCHANGE_TAC; ACCEPT_TAC th])]);;

(* Every message can be passed to the split adapter using these witnesses. *)
let SHA256_MESSAGE_BLOCK_DECOMPOSITION = prove
 (`!msg:byte list. ?blocks tail. APPEND blocks tail = msg /\
     LENGTH blocks = 64*(LENGTH msg DIV 64) /\ LENGTH tail < 64`,
  GEN_TAC THEN MAP_EVERY EXISTS_TAC
    [`SUB_LIST(0,64*(LENGTH msg DIV 64)) (msg:byte list)`;
     `SUB_LIST(64*(LENGTH msg DIV 64),LENGTH msg-64*(LENGTH msg DIV 64)) (msg:byte list)`] THEN
  REWRITE_TAC[SUB_LIST_TOPSPLIT;LENGTH_SUB_LIST] THEN
  MP_TAC(SPECL [`LENGTH(msg:byte list)`;`64`] DIVISION) THEN REWRITE_TAC[ARITH] THEN ARITH_TAC);;
