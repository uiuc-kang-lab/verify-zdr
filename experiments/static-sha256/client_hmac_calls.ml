let client_hmac_mc = define_word_list "client_hmac_mc" (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_HMAC_BIN")));;
let CLIENT_HMAC_EXEC = ARM_MK_EXEC_RULE client_hmac_mc;;
let client_wipe_mc = define_word_list "client_wipe_mc" (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_WIPE_BIN")));;
let CLIENT_WIPE_EXEC = ARM_MK_EXEC_RULE client_wipe_mc;;
let client_hmac_hash_offset = mk_small_numeral (0x51372c-0x384dc4);;
let CLIENT_HMAC_FIRST_HASH_PAD_VALUES = prove
 (vsubst [client_hmac_hash_offset,`hashpc:num`]
  `!pc sp result receiver key data len fp lr x19 x20 k.
     aligned 16 sp /\ nonoverlapping (word pc,292) (sp,192) /\
     nonoverlapping (key,32) (sp,192)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) client_hmac_mc /\ read PC s = word pc /\
            read SP s = word_add sp (word 192) /\
            C_ARGUMENTS [result;receiver;key;data;len] s /\
            read X29 s = fp /\ read X30 s = lr /\ read X19 s = x19 /\ read X20 s = x20 /\
            read (memory :> bytes(key,32)) s = val k)
       (\s. read PC s = word(pc+hashpc) /\ read X30 s = word(pc+88) /\
            read SP s = sp /\ read X29 s = word_add sp (word 160) /\
            read X19 s = receiver /\ read X20 s = result /\
            C_ARGUMENTS [receiver;sp;word 64;data;len] s /\ read X8 s = word_add sp (word 128) /\
            read (memory :> bytes(sp,64)) s = candidate_hmac_pad k (word 0x36) /\
            read (memory :> bytes(word_add sp (word 64),64)) s = candidate_hmac_pad k (word 0x5c) /\
            read (memory :> bytes64(word_add sp (word 160))) s = fp /\
            read (memory :> bytes64(word_add sp (word 168))) s = lr /\
            read (memory :> bytes64(word_add sp (word 176))) s = x20 /\
            read (memory :> bytes64(word_add sp (word 184))) s = x19)
       (MAYCHANGE [PC;SP;X0;X1;X2;X8;X19;X20;X29;X30] ,,
        MAYCHANGE [Q0;Q1;Q2;Q3;Q4] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,192)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS;CANDIDATE_HMAC_KEY_BYTES;CONJUNCT1 READ_MEMORY_BYTESIZED_UNSPLIT] THEN
  ARM_SIM_TAC CLIENT_HMAC_EXEC (1--22) THEN
  REWRITE_TAC[CANDIDATE_HMAC_PAD_BYTES;candidate_hmac_pad;VAL_EQ;
              READ_MEMORY_BYTESIZED_SPLIT_512;CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;
              GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN (CONV_TAC WORD_RULE ORELSE BITBLAST_TAC));;
let CLIENT_HMAC_SECOND_HASH_PAD_VALUES = prove
 (vsubst [client_hmac_hash_offset,`hashpc:num`]
  `!pc sp result receiver k digest.
     ensures arm
       (\s. aligned_bytes_loaded s (word pc) client_hmac_mc /\
            read PC s = word(pc+88) /\ read SP s = sp /\
            read X29 s = word_add sp (word 160) /\ read X19 s = receiver /\ read X20 s = result /\
            read (memory :> bytes(word_add sp (word 64),64)) s = candidate_hmac_pad k (word 0x5c) /\
            read (memory :> bytes(word_add sp (word 128),32)) s = digest)
       (\s. read PC s = word(pc+hashpc) /\ read X30 s = word(pc+116) /\
            read SP s = sp /\ read X29 s = word_add sp (word 160) /\
            read X19 s = receiver /\ read X20 s = result /\
            C_ARGUMENTS [receiver;word_add sp (word 64);word 64;word_add sp (word 128);word 32] s /\
            read X8 s = result /\
            read (memory :> bytes(word_add sp (word 64),64)) s = candidate_hmac_pad k (word 0x5c) /\
            read (memory :> bytes(word_add sp (word 128),32)) s = digest)
       (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ARM_SIM_TAC CLIENT_HMAC_EXEC (1--7) THEN CONV_TAC WORD_RULE);;
