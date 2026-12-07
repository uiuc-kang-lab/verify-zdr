(* Snow returns 16 for the empty handshake. Noise retires the cipher key,
   checks that exact return value and invokes the shared SHA-256 adapter on
   the 32-byte associated-data hash followed by the emitted 16-byte tag. *)
let NOISE_WRITER_LENGTH_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "noise_writer_length_mc" 532 8;;
let NOISE_WRITER_HASH_CALL_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "noise_writer_hash_call_mc" 556 40;;

let CANDIDATE_NOISE_WRITER_RETIRE_HASH_ENTRY =
  let actual = prove
  (`!pc sp obj receiver ad tag. pc = 0xb06eb8 /\ aligned 16 sp /\
     ALLPAIRS nonoverlapping [(sp,400);(obj,32)] [(word pc,1364);(word 0xb41e90,12);(word 0x202d38,32)] /\
     nonoverlapping (sp,400) (obj,32)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s = word(pc+532) /\
           aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\ read X0 s = word 16 /\ read SP s = sp /\
           read X21 s = receiver /\ read X22 s = obj /\ read X24 s = word_add sp (word 160) /\
           read X25 s = word 0xb41e90 /\ read X26 s = word 16 /\ read X29 s = word_add sp (word 304) /\
           read (memory :> bytes128(word 0x202d38)) s = word 0 /\ read (memory :> bytes128(word 0x202d48)) s = word 0 /\
           read (memory :> bytes256(word_add sp (word 32))) s = ad /\
           read (memory :> bytes128(word_add sp (word 224))) s = tag)
      (\s. read PC s = word 0xb0ec5c /\ read X30 s = word(pc+596) /\ read SP s = sp /\
           C_ARGUMENTS [receiver;word_add sp (word 32);word 32;word_add sp (word 224);word 16] s /\
           read X8 s = word_add sp (word 192) /\ read (memory :> bytes256 obj) s = word 0 /\
           read (memory :> bytes256(word_add sp (word 32))) s = ad /\
           read (memory :> bytes128(word_add sp (word 224))) s = tag)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X23;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [Q0;Q1] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 160),8);memory :> bytes(word_add sp (word 288),8);
                  memory :> bytes(obj,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;SOME_FLAGS;C_ARGUMENTS;NATIVE_CIPHER_SET_IMAGE] THEN
  DISCH_THEN(fun h -> let fix = CONJUNCT1 h in STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
  SUBGOAL_THEN `nonoverlapping (sp:int64,400) (word 0x202d48:int64,16)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM(WORD_RULE `word_add (word 0x202d38) (word 16):int64 = word 0x202d48`)] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NOISE_WRITER_LENGTH_EXEC (1--2) THEN
  MP_TAC(SPECL [`pc:num`;`obj:int64`] CANDIDATE_NOISE_WRITER_CIPHER_CLEAR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN (ACCEPT_TAC fix ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
  REWRITE_TAC[NATIVE_CIPHER_SET_IMAGE] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ARM_BIGSTEP_TAC NOISE_WRITER_LENGTH_EXEC "s3" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ARM_STEPS_TAC NOISE_WRITER_HASH_CALL_EXEC (4--13) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[fix] THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))) in
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[] (SPEC `0xb06eb8` actual));;
