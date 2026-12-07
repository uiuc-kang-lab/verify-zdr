(* The two linked vector stores each emit four SHA-256 words in network order.
   words are placed low-to-high in the little-endian bytes128 component. *)
let sha256_pack4 = new_definition
 `sha256_pack4 (a:int32) (b:int32) (c:int32) (d:int32) =
    (word_join (word_join d c:int64) (word_join b a:int64):int128)`;;

let sha256_digest_at = new_definition
 `sha256_digest_at out ((a,b,c,d),(e,f,g,h)) s <=>
    read (memory :> bytes128 out) s =
      sha256_pack4 (word_bytereverse a) (word_bytereverse b) (word_bytereverse c) (word_bytereverse d) /\
    read (memory :> bytes128(word_add out (word 16))) s =
      sha256_pack4 (word_bytereverse e) (word_bytereverse f) (word_bytereverse g) (word_bytereverse h)`;;

(* Numeric form used by the streaming and HMAC memory contracts. Its
   least significant byte is the first byte at the destination address. *)
let sha256_digest_num = new_definition
 `sha256_digest_num ((a,b,c,d),(e,f,g,h)) =
    val (word_join
      (sha256_pack4 (word_bytereverse e) (word_bytereverse f) (word_bytereverse g) (word_bytereverse h))
      (sha256_pack4 (word_bytereverse a) (word_bytereverse b) (word_bytereverse c) (word_bytereverse d)):int256)`;;

let SHA256_DIGEST_VALUE = prove
 (`!out v s. sha256_digest_at out v s <=>
     read (memory :> bytes(out,32)) s = sha256_digest_num v`,
  let word_read = prove(`!n. (read asword n):int256 = word n`,
    REWRITE_TAC[asword; through; read]) in
  let value = prove
   (`!out s. read (memory :> bytes(out,32)) (s:armstate) = val(read (memory :> bytes256 out) s)`,
    REWRITE_TAC[bytes256;READ_COMPONENT_COMPOSE;word_read;VAL_WORD;DIMINDEX_256;
                GSYM(ARITH_RULE `8*32=256`);READ_BYTES_MOD_LEN]) in
  REWRITE_TAC[FORALL_PAIR_THM;sha256_digest_at;sha256_digest_num;value;VAL_EQ;
              CONJUNCT1 READ_MEMORY_BYTESIZED_UNSPLIT] THEN
  REPEAT GEN_TAC THEN CONV_TAC (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REFL_TAC);;

let SHA256_STATE_PACKED = prove
 (`!obj a b c d e f g h s. sha256_state_at obj ((a,b,c,d),(e,f,g,h)) s
    ==> read (memory :> bytes128 obj) s = sha256_pack4 a b c d /\
        read (memory :> bytes128(word_add obj (word 16))) s = sha256_pack4 e f g h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sha256_state_at] THEN STRIP_TAC THEN
  REWRITE_TAC[sha256_pack4; el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);
              el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT); GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let SHA_RESULT_POSTCOMPRESS_BYTES = prove
 (`!pc sp out obj fp lr r19 r20 r21 r22 r23 a b c d e f g h.
    pc = 0xb42850 /\ aligned 16 sp /\ nonoverlapping (out,32) (sp,256) /\
    nonoverlapping (obj,105) (out,32) /\ nonoverlapping (obj,105) (sp,256) /\
    nonoverlapping (obj,105) (word 0x200600,16) /\
    ALLPAIRS nonoverlapping [(sp,129);(out,32);(obj,105)] [(word pc,492)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word(pc+172) /\
          sha256_state_at obj ((a,b,c,d),(e,f,g,h)) s /\
          read (memory :> bytes128(word 0x200600)) s = word 0xffffffe8fffffff0fffffff800000000 /\
          read X21 s = obj /\ read X20 s = word 32 /\
          read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
          read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
          read SP s = sp /\ read X29 s = word_add sp (word 192) /\ read X19 s = out /\
          read (memory :> bytes64(word_add sp (word 192))) s = fp /\
          read (memory :> bytes64(word_add sp (word 200))) s = lr /\
          read (memory :> bytes64(word_add sp (word 208))) s = r23 /\
          read (memory :> bytes64(word_add sp (word 224))) s = r22 /\
          read (memory :> bytes64(word_add sp (word 232))) s = r21 /\
          read (memory :> bytes64(word_add sp (word 240))) s = r20 /\
          read (memory :> bytes64(word_add sp (word 248))) s = r19)
     (\s. sha256_digest_at out ((a,b,c,d),(e,f,g,h)) s /\
          read PC s = lr /\ read SP s = word_add sp (word 256) /\
          read X29 s = fp /\ read X30 s = lr /\ read X23 s = r23 /\
          read X22 s = r22 /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
          read (memory :> bytes128 obj) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
          read (memory :> bytes128(word_add obj (word 16))) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
          read (memory :> bytes64(word_add obj (word 32))) s = word 0 /\
          read (memory :> bytes8(word_add obj (word 104))) s = word 0)
     (MAYCHANGE [PC; SP; X8; X19; X20; X21; X22; X23; X29; X30] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(out,32); memory :> bytes(sp,129); memory :> bytes(obj,105)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS;sha256_pack4;sha256_digest_at] THEN
  DISCH_THEN(fun pre ->
  STRIP_ASSUME_TAC(CONJUNCT2 pre) THEN
  let locate = FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_comb(lhs(concl th)) && rator(lhs(concl th)) = `read X8`
    then ASSUME_TAC(CONV_RULE (RAND_CONV(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
            (REWRITE_RULE[CONJUNCT1 pre] th))
    else failwith "expected linked data address") in
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[sha256_pack4] o MATCH_MP SHA256_STATE_PACKED) THEN
  ARM_STEPS_TAC SHA_RESULT_EXEC (1--2) THEN locate THEN
  ARM_STEPS_TAC SHA_RESULT_EXEC (3--12) THEN locate THEN
  ARM_STEPS_TAC SHA_RESULT_EXEC (13--74) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[sha256_pack4] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_REDUCE_CONV THEN BITBLAST_TAC));;
