(* The caller supplies an empty plaintext. The 32-byte output of the first
   stream invocation is the Poly1305 one-time key for this handshake. *)
let CLIENT_SNOW_BLOCK_ZERO_CALL = prove
 (`!pc sp key k nonce. pc=0x5149b8 /\ aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,512)]
        [(word pc,1040);(key,32);(word 0x201200,16)]
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_snow_encrypt_mc /\ read PC s=word(pc+84) /\
           read SP s=sp /\ read X29 s=word_add sp(word 512) /\ read X24 s=key /\ read X25 s=nonce /\
           read(memory :> bytes256 key) s=k /\
           read(memory :> bytes128(word 0x201200)) s=word 0x6b20657479622d323320646e61707865)
      (\s. read PC s=word(pc+10676) /\ read X30 s=word(pc+524) /\
           C_ARGUMENTS [word_add sp(word 320);word_add sp(word 464);word 32] s /\
           read(memory :> bytes128(word_add sp(word 320))) s=word 0x6b20657479622d323320646e61707865 /\
           read(memory :> bytes256(word_add sp(word 336))) s=k /\
           read(memory :> bytes64(word_add sp(word 368))) s=word 0 /\ read(memory :> bytes64(word_add sp(word 376))) s=nonce /\
           read(memory :> bytes8(word_add sp(word 448))) s=word 0 /\ read(memory :> bytes256(word_add sp(word 464))) s=word 0)
      (MAYCHANGE [PC;X0;X1;X2;X8;X9;X10;X30] ,, MAYCHANGE [Q0;Q1] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,512)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;C_ARGUMENTS] THEN DISCH_THEN(fun guard->
  STRIP_ASSUME_TAC(CONJUNCT2 guard) THEN REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th->if is_eq(concl th) && rhs(concl th)=`k:int256` then
    STRIP_ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[READ_MEMORY_BYTESIZED_UNSPLIT;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]th))
    else failwith "key split") THEN
  ARM_STEPS_TAC CLIENT_SNOW_ENCRYPT_EXEC (1--97) THEN
  FIRST_ASSUM(fun th->if is_eq(concl th) && rator(lhs(concl th))=`read X8` then
    ASSUME_TAC(CONV_RULE(RAND_CONV(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))(REWRITE_RULE[CONJUNCT1 guard]th))
    else failwith "sigma address") THEN
  ARM_STEPS_TAC CLIENT_SNOW_ENCRYPT_EXEC (98--110) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN (CONV_TAC WORD_RULE ORELSE
   (CONV_TAC(READ_MEMORY_SPLIT_CONV 1) THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (CONV_TAC(READ_MEMORY_SPLIT_CONV 5) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN BITBLAST_TAC))));;
