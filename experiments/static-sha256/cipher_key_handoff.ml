(* The writer loads the second HKDF output from its stack, calls the setter
   through the vtable, and passes that same initialized receiver to Snow. *)
let CIPHER_WRITE_KEY_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "candidate_cipher_write_key_mc" 460 72;;

let writer_key_handoff_proof check = check
 (`!pc sp holder obj lo hi.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,400);(obj,32)]
      [(word pc,1364);(word 0xb41e90,12);(holder,56);(word 0xbae518,8);(word 0xbae520,8)] /\
    nonoverlapping (sp,400) (obj,32) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\
          aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\
          read PC s = word(pc+460) /\ read SP s = sp /\ read X29 s = word_add sp (word 304) /\
          read X21 s = holder /\ read X1 s = word_add sp (word 256) /\
          read (memory :> bytes64(word_add holder (word 40))) s = obj /\
          read (memory :> bytes64(word_add holder (word 48))) s = word 0xbae4f8 /\
          read (memory :> bytes64(word 0xbae518)) s = word 0xb41e90 /\
          read (memory :> bytes64(word 0xbae520)) s = word 0xb42330 /\
          read (memory :> bytes128(word_add sp (word 128))) s = lo /\
          read (memory :> bytes128(word_add sp (word 144))) s = hi)
     (\s. read PC s = word 0xb42330 /\ read X30 s = word(pc+532) /\
          C_ARGUMENTS [obj;word 0;word_add sp (word 32);word 32;word_add sp (word 303);
                       word 0;word_add sp (word 224);word 16] s /\
          read (memory :> bytes128 obj) s = lo /\
          read (memory :> bytes128(word_add obj (word 16))) s = hi)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X22;X23;X25;X26;X30] ,,
      MAYCHANGE [Q0;Q1] ,, MAYCHANGE [memory :> bytes(sp,400);memory :> bytes(obj,32)] ,,
      MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;C_ARGUMENTS;NATIVE_CIPHER_SET_IMAGE] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CIPHER_WRITE_KEY_EXEC (1--7) THEN
  MP_TAC(SPECL [`0xb41e90`;`obj:int64`;`word_add sp (word 256):int64`;`lo:int128`;`hi:int128`;
                `word(pc+488):int64`] CANDIDATE_NOISE_CIPHER_SET) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  REWRITE_TAC[NATIVE_CIPHER_SET_IMAGE] THEN ARM_BIGSTEP_TAC CIPHER_WRITE_KEY_EXEC "s8" THEN
  TRY (ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH] THEN NO_TAC) THEN
  ARM_STEPS_TAC CIPHER_WRITE_KEY_EXEC (9--19) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let CANDIDATE_NOISE_WRITER_KEY_HANDOFF = writer_key_handoff_proof prove;;

let CIPHER_READ_KEY_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "candidate_cipher_read_key_mc" 472 372;;

let reader_key_handoff_proof check = check
 (`!pc sp holder obj msg lo hi.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,560);(obj,32)]
      [(word pc,2136);(word 0xb41e90,12);(holder,56);(word 0xbae518,8);(word 0xbae528,8)] /\
    nonoverlapping (sp,560) (obj,32) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_read_handshake_mc /\
          aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\
          read PC s = word(pc+472) /\ read SP s = sp /\ read X29 s = word_add sp (word 560) /\
          read X22 s = holder /\ read X21 s = msg /\ read X1 s = word_add sp (word 496) /\
          read (memory :> bytes64(word_add holder (word 40))) s = obj /\
          read (memory :> bytes64(word_add holder (word 48))) s = word 0xbae4f8 /\
          read (memory :> bytes64(word 0xbae518)) s = word 0xb41e90 /\
          read (memory :> bytes64(word 0xbae528)) s = word 0xb41eac /\
          read (memory :> bytes128(word_add sp (word 384))) s = lo /\
          read (memory :> bytes128(word_add sp (word 400))) s = hi)
     (\s. read PC s = word 0xb41eac /\ read X30 s = word(pc+844) /\
          read X8 s = word_add sp (word 352) /\
          C_ARGUMENTS [obj;word 0;word_add sp (word 160);word 32;word_add msg (word 32);
                       word 16;word_add sp (word 543);word 0] s /\
          read (memory :> bytes128 obj) s = lo /\
          read (memory :> bytes128(word_add obj (word 16))) s = hi)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X23;X24;X25;X26;X27;X28;X30] ,,
      MAYCHANGE [Q0;Q1] ,, MAYCHANGE [memory :> bytes(sp,560);memory :> bytes(obj,32)] ,,
      MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;C_ARGUMENTS;NATIVE_CIPHER_SET_IMAGE] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CIPHER_READ_KEY_EXEC (1--82) THEN
  MP_TAC(SPECL [`0xb41e90`;`obj:int64`;`word_add sp (word 496):int64`;`lo:int128`;`hi:int128`;
                `word(pc+800):int64`] CANDIDATE_NOISE_CIPHER_SET) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  REWRITE_TAC[NATIVE_CIPHER_SET_IMAGE] THEN ARM_BIGSTEP_TAC CIPHER_READ_KEY_EXEC "s83" THEN
  TRY (ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH] THEN NO_TAC) THEN
  ARM_STEPS_TAC CIPHER_READ_KEY_EXEC (84--94) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let CANDIDATE_NOISE_READER_KEY_HANDOFF = reader_key_handoff_proof prove;;
