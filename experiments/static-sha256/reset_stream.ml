(* FIPS 180-4 section 5.3.3. The input theorem indexes these words in order. *)
let sha256_standard_iv = new_definition
 `sha256_standard_iv i =
    EL i (MAP (word:num->int32)
      [0x6a09e667;0xbb67ae85;0x3c6ef372;0xa54ff53a;
       0x510e527f;0x9b05688c;0x1f83d9ab;0x5be0cd19])`;;

let CANDIDATE_SHA256_RESET_STREAM_STATE = prove
 (`!pc obj lr input.
   pc = 0xb4282c /\ nonoverlapping (obj,105) (word pc,36)
   ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) sha256_reset_mc /\ read PC s = word pc /\
            read X0 s = obj /\ read X30 s = lr /\
            read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
            read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f)
       (\s. read PC s = lr /\ sha256_state_at obj (sha256_chain sha256_standard_iv input 0) s /\
            read (memory :> bytes64(word_add obj (word 32))) s = word 0 /\
            read (memory :> bytes8(word_add obj (word 104))) s = word 0)
       (MAYCHANGE [PC; X8] ,, MAYCHANGE [Q0; Q1; Q2] ,,
        MAYCHANGE [memory :> bytes(obj,105)] ,, MAYCHANGE [events])`,
  let split = REWRITE_CONV[READ_MEMORY_BYTESIZED_UNSPLIT;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]
              THENC NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let reset = SPEC_ALL CANDIDATE_SHA256_RESET_SUBROUTINE in
  let post = el 2 (snd(strip_comb(snd(dest_imp(concl reset))))) in
  ENSURES_POSTCONDITION_TAC post THEN BETA_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[CONJUNCT1 sha256_chain;sha256_standard_iv;MAP;sha256_state_at] THEN
    CONV_TAC (DEPTH_CONV EL_CONV) THEN CONV_TAC split THEN MESON_TAC[];
    ASM_MESON_TAC[reset]]);;

let SHA256_STANDARD_IV_RESTART = prove
 (`!input. sha256_words (sha256_chain sha256_standard_iv input 0) = sha256_standard_iv`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM;CONJUNCT1 sha256_chain;sha256_words;sha256_standard_iv;MAP] THEN
  CONV_TAC (DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

(* Reduce a one-block published message vector from the unpadded octet list.
   The schedule and all 64 rounds are evaluated by the reference conversion. *)
let sha256_message_vector msg =
  let short = SPECL [`sha256_standard_iv`;`[]:byte list`;msg;`0`] SHA256_MESSAGE_PADDED_RESULT in
  let one = CONV_RULE (LAND_CONV (RAND_CONV NUM_SUC_CONV))
                      (INST [`0`,`i:num`] (CONJUNCT2 sha256_chain)) in
  let th = REWRITE_RULE[APPEND;LENGTH;num_of_bytelist;SHA256_STANDARD_IV_RESTART;sha256_padded_result] short in
  let th = CONV_RULE (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV THENC
                      REWRITE_CONV[COND_CLAUSES;IMP_CLAUSES;one;SHA256_STANDARD_IV_RESTART] THENC
                      NUM_REDUCE_CONV) th in
  CONV_RULE (RAND_CONV (SHA256_COMPRESS_CONV [sha256_standard_iv;sha256_block_words])) th;;

let SHA256_MESSAGE_EMPTY = prove
 (`sha256_message_state sha256_standard_iv [] =
    ((word 0xe3b0c442,word 0x98fc1c14,word 0x9afbf4c8,word 0x996fb924),
     (word 0x27ae41e4,word 0x649b934c,word 0xa495991b,word 0x7852b855))`,
  MATCH_ACCEPT_TAC (sha256_message_vector `[]:byte list`));;

let SHA256_MESSAGE_ABC = prove
 (`sha256_message_state sha256_standard_iv [word 97;word 98;word 99] =
    ((word 0xba7816bf,word 0x8f01cfea,word 0x414140de,word 0x5dae2223),
     (word 0xb00361a3,word 0x96177a9c,word 0xb410ff61,word 0xf20015ad))`,
  MATCH_ACCEPT_TAC (sha256_message_vector `[word 97;word 98;word 99]:byte list`));;
