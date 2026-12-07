(* The Noise HMAC takes a 32-byte key. Its little-endian word representation
   is zero-extended to the 64-byte SHA-256 block before XOR with the pad. *)
let candidate_hmac_pad = new_definition
 `candidate_hmac_pad (key:int256) (b:byte) =
    val(word_xor (word_zx key:int512) (word_duplicate b))`;;

(* Each of the first 32 bytes is the corresponding key byte XOR the pad.
   The remaining 32 bytes are the pad byte. Byte zero is least significant. *)
let CANDIDATE_HMAC_PAD_BYTE = prove
 (`!k b i. i < 64
           ==> (word_subword (word(candidate_hmac_pad k b):int512) (8*i,8):byte) =
               (if i < 32 then word_xor (word_subword k (8*i,8)) b else b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[candidate_hmac_pad;WORD_VAL;WORD_SUBWORD_XOR] THEN
  SUBGOAL_THEN `word_subword (word_duplicate (b:byte):int512) (8*i,8):byte = b` SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `word_duplicate (b:byte):byte` THEN CONJ_TAC THENL
     [MATCH_MP_TAC WORD_SUBWORD_DUPLICATE_DUPLICATE THEN
    REWRITE_TAC[DIMINDEX_8;DIMINDEX_512;MOD_MULT;LE_REFL] THEN ASM_ARITH_TAC;
      REWRITE_TAC[WORD_DUPLICATE_REFL]];
    COND_CASES_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC WORD_SUBWORD_ZX THEN
      REWRITE_TAC[DIMINDEX_8;DIMINDEX_256;DIMINDEX_512] THEN ARITH_TAC;
      SUBGOAL_THEN `word_subword (word_zx (k:int256):int512) (8*i,8):byte = word 0`
        SUBST1_TAC THENL
       [MATCH_MP_TAC WORD_SUBWORD_ZX_TRIVIAL THEN
        REWRITE_TAC[DIMINDEX_256;DIMINDEX_512] THEN ASM_ARITH_TAC;
        REWRITE_TAC[WORD_XOR_0]]]]);;

let CANDIDATE_HMAC_PAD_BYTES = prove
 (`!a s. read (memory :> bytes(a,64)) s = val(read (memory :> bytes512 a) s)`,
  REWRITE_TAC[BYTES512_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_512] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CANDIDATE_HMAC_KEY_BYTES = prove
 (`!a s k. read (memory :> bytes(a,32)) s = val k <=> read (memory :> bytes256 a) s = k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ;BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CANDIDATE_HMAC_FIRST_HASH_PAD_VALUES = prove
 (vsubst [candidate_hmac_hash_offset,`hashpc:num`]
  `!pc sp result receiver key data len fp lr x19 x20 k.
     aligned 16 sp /\ nonoverlapping (word pc,284) (sp,192) /\
     nonoverlapping (key,32) (sp,192)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hmac_mc /\ read PC s = word pc /\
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
  ARM_SIM_TAC CANDIDATE_HMAC_EXEC (1--22) THEN
  REWRITE_TAC[CANDIDATE_HMAC_PAD_BYTES;candidate_hmac_pad;VAL_EQ;
              READ_MEMORY_BYTESIZED_SPLIT_512;CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;
              GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN (CONV_TAC WORD_RULE ORELSE BITBLAST_TAC));;

(* The first hash has returned. Seven instructions select the outer pad and
   its 32-byte digest input, without changing either byte string. *)
let CANDIDATE_HMAC_SECOND_HASH_PAD_VALUES = prove
 (vsubst [candidate_hmac_hash_offset,`hashpc:num`]
  `!pc sp result receiver k digest.
     ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hmac_mc /\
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
  ARM_SIM_TAC CANDIDATE_HMAC_EXEC (1--7) THEN CONV_TAC WORD_RULE);;
