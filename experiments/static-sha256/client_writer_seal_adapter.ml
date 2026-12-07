(* The selected client passes a ninth argument on the incoming stack: the
   capacity of the caller-provided ciphertext buffer. *)
let client_writer_seal_mc = define_word_list "client_writer_seal_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_WRITER_SEAL_BIN")));;
let CLIENT_WRITER_SEAL_EXEC = ARM_MK_EXEC_RULE client_writer_seal_mc;;
let client_snow_cipher_set_mc = define_word_list "client_snow_cipher_set_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_SNOW_CIPHER_SET_BIN")));;
let CLIENT_SNOW_CIPHER_SET_EXEC = ARM_MK_EXEC_RULE client_snow_cipher_set_mc;;

let CLIENT_SNOW_CIPHER_SET = prove
 (`!pc obj key value lr. nonoverlapping(obj,32)(word pc,12) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_snow_cipher_set_mc /\ read PC s=word pc /\
         read X0 s=obj /\ read X1 s=key /\ read X30 s=lr /\ read(memory :> bytes256 key) s=value)
    (\s. read PC s=lr /\ read(memory :> bytes256 obj) s=value)
    (MAYCHANGE [PC] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(obj,32)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN client_writer_split256 `value:int256` THEN
  ARM_STEPS_TAC CLIENT_SNOW_CIPHER_SET_EXEC (1--3) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(READ_MEMORY_SPLIT_CONV 1) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let CLIENT_SEAL_SET_CALL = prove
 (`!pc sp receiver obj table setter key nonce ad adlen msg msglen out cap lr.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,112)] [(word pc,228);(receiver,64);(table,48)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_writer_seal_mc /\ read PC s=word pc /\
          read SP s=word_add sp(word 112) /\ read X30 s=lr /\
          C_ARGUMENTS [receiver;key;nonce;ad;adlen;msg;msglen;out] s /\
          read(memory :> bytes64(word_add sp(word 112))) s=cap /\
          read(memory :> bytes64(word_add receiver(word 48))) s=obj /\
          read(memory :> bytes64(word_add receiver(word 56))) s=table /\
          read(memory :> bytes64(word_add table(word 32))) s=setter)
     (\s. read PC s=setter /\ read X30 s=word(pc+76) /\ read X0 s=obj /\ read X1 s=key /\ read SP s=sp /\
          read X19 s=out /\ read X20 s=msglen /\ read X21 s=msg /\ read X22 s=adlen /\ read X23 s=ad /\
          read X24 s=nonce /\ read X25 s=obj /\ read X26 s=cap /\ read X27 s=table /\ read X28 s=setter /\
          read(memory :> bytes64(word_add sp(word 24))) s=lr)
     (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
      MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp(word 16),96)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;C_ARGUMENTS] THEN STRIP_TAC THEN ARM_SIM_TAC CLIENT_WRITER_SEAL_EXEC (1--19));;

let CLIENT_SEAL_ENCRYPT_CALL = prove
 (`!pc obj table encrypt nonce ad adlen msg msglen out cap. ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_writer_seal_mc /\ read PC s=word(pc+76) /\
         read X19 s=out /\ read X20 s=msglen /\ read X21 s=msg /\ read X22 s=adlen /\ read X23 s=ad /\
         read X24 s=nonce /\ read X25 s=obj /\ read X26 s=cap /\ read X27 s=table /\
         read(memory :> bytes64(word_add table(word 40))) s=encrypt)
    (\s. read PC s=encrypt /\ read X30 s=word(pc+116) /\ C_ARGUMENTS [obj;nonce;ad;adlen;msg;msglen;out;cap] s)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_WRITER_SEAL_EXEC (1--10));;

let CLIENT_SEAL_RETIRE_CALL = prove
 (`!pc sp obj setter count. pc=0x5138c8 /\ aligned 16 sp /\ nonoverlapping(sp,8)(word pc,228)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) client_writer_seal_mc /\ read PC s=word(pc+116) /\ read SP s=sp /\
           read X25 s=obj /\ read X28 s=setter /\ read X0 s=count)
      (\s. read PC s=setter /\ read X30 s=word(pc+140) /\ read X0 s=obj /\ read X1 s=word 0x22e340 /\ read X19 s=count)
      (MAYCHANGE [PC;X0;X1;X19;X30] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,8)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun guards->STRIP_ASSUME_TAC(CONJUNCT2 guards) THEN ARM_SIM_TAC CLIENT_WRITER_SEAL_EXEC (1--6) THEN
   REWRITE_TAC[CONJUNCT1 guards] THEN CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV))));;

let CLIENT_SEAL_RETURN = prove
 (`!pc sp msglen lr. aligned 16 sp /\ nonoverlapping(sp,112)(word pc,228) ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_writer_seal_mc /\ read PC s=word(pc+140) /\ read SP s=sp /\
          read X19 s=word_add msglen(word 16) /\ read X20 s=msglen /\ read(memory :> bytes64(word_add sp(word 24))) s=lr)
     (\s. read PC s=lr /\ read SP s=word_add sp(word 112) /\ read X0 s=word_add msglen(word 16) /\ read X30 s=lr)
     (MAYCHANGE [PC;SP;X0;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp(word 8),8)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN ARM_SIM_TAC CLIENT_WRITER_SEAL_EXEC (1--13));;
