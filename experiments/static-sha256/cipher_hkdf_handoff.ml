(* After the last HKDF expansion returns, Noise wipes its intermediate
   buffer and copies the first output. The second output survives these
   instructions in its original stack slot, ready for the cipher setter. *)
let CIPHER_HKDF_CLEAR_IMAGE =
  AEAD_FINAL_CODE_IMAGE `clear_bytes_mc:byte list` CLEAR_BYTES_EXEC;;

let CIPHER_WRITER_AFTER_HKDF_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "candidate_cipher_write_after_hkdf_mc" 308 152;;

let writer_after_hkdf_proof check = check
 (`!pc sp lo hi. pc = 0xb06eb8 /\ aligned 16 sp /\ val sp + 400 < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(sp,400)] [(word pc,1364);(word 0xb4153c,24)] ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\
          aligned_bytes_loaded s (word 0xb4153c) clear_bytes_mc /\
          read PC s = word(pc+308) /\ read SP s = sp /\ read X29 s = word_add sp (word 304) /\
          read (memory :> bytes128(word_add sp (word 128))) s = lo /\
          read (memory :> bytes128(word_add sp (word 144))) s = hi)
     (\s. read PC s = word(pc+460) /\ read X1 s = word_add sp (word 256) /\
          read (memory :> bytes128(word_add sp (word 128))) s = lo /\
          read (memory :> bytes128(word_add sp (word 144))) s = hi)
     (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(sp,400)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;CIPHER_HKDF_CLEAR_IMAGE;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun h -> let phys=CONJUNCT1 h in STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CIPHER_WRITER_AFTER_HKDF_EXEC (1--3) THEN
  MP_TAC(SPECL [`word_add sp (word 160):int64`;`33`;`0xb4153c`;`word(pc+320):int64`]
          CLEAR_BYTES_SUBROUTINE_CORRECT) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a+400<b ==> a+160<b`] THEN ASM_ARITH_TAC;
      NONOVERLAPPING_TAC]; ALL_TAC] THEN
  REWRITE_TAC[CIPHER_HKDF_CLEAR_IMAGE;C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC CIPHER_WRITER_AFTER_HKDF_EXEC "s4" THEN
  TRY (ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH] THEN REWRITE_TAC[phys] THEN CONV_TAC (DEPTH_CONV (NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)) THEN NO_TAC) THEN
  ARM_STEPS_TAC CIPHER_WRITER_AFTER_HKDF_EXEC (5--39) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_GPRS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS] THEN
   CONV_TAC WORD_RULE));;

let CANDIDATE_WRITER_AFTER_HKDF = writer_after_hkdf_proof prove;;

let CIPHER_READER_AFTER_HKDF_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "candidate_cipher_read_after_hkdf_mc" 308 164;;

let reader_after_hkdf_proof check = check
 (`!pc sp lo hi. pc = 0xb06660 /\ aligned 16 sp /\ val sp + 560 < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(sp,560)] [(word pc,2136);(word 0xb4153c,24)] ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\
          aligned_bytes_loaded s (word 0xb4153c) clear_bytes_mc /\
          read PC s = word(pc+308) /\ read SP s = sp /\ read X29 s = word_add sp (word 560) /\
          read (memory :> bytes128(word_add sp (word 384))) s = lo /\
          read (memory :> bytes128(word_add sp (word 400))) s = hi)
     (\s. read PC s = word(pc+472) /\ read X1 s = word_add sp (word 496) /\
          read (memory :> bytes128(word_add sp (word 384))) s = lo /\
          read (memory :> bytes128(word_add sp (word 400))) s = hi)
     (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(sp,560)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;CIPHER_HKDF_CLEAR_IMAGE;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun h -> let phys=CONJUNCT1 h in STRIP_ASSUME_TAC(CONJUNCT2 h) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CIPHER_READER_AFTER_HKDF_EXEC (1--3) THEN
  MP_TAC(SPECL [`word_add sp (word 496):int64`;`33`;`0xb4153c`;`word(pc+320):int64`]
          CLEAR_BYTES_SUBROUTINE_CORRECT) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `a+560<b ==> a+496<b`] THEN ASM_ARITH_TAC;
      NONOVERLAPPING_TAC]; ALL_TAC] THEN
  REWRITE_TAC[CIPHER_HKDF_CLEAR_IMAGE;C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC CIPHER_READER_AFTER_HKDF_EXEC "s4" THEN
  TRY (ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH] THEN REWRITE_TAC[phys] THEN CONV_TAC (DEPTH_CONV (NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)) THEN NO_TAC) THEN
  ARM_STEPS_TAC CIPHER_READER_AFTER_HKDF_EXEC (5--42) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_GPRS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS] THEN
   CONV_TAC WORD_RULE));;

let CANDIDATE_READER_AFTER_HKDF = reader_after_hkdf_proof prove;;
