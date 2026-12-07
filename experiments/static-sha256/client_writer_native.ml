(* The selected client's writer has a 368-byte frame. Each call and cleanup
   below uses the original client ELF's linked bytes and address. *)
let client_noise_writer_mc = define_word_list "client_noise_writer_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_WRITE_HANDSHAKE_BIN")));;
let CLIENT_NOISE_WRITER_EXEC = ARM_MK_EXEC_RULE client_noise_writer_mc;;
let client_noise_drop_mc = define_word_list "client_noise_drop_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_WRITER_DROP_BIN")));;
let CLIENT_NOISE_DROP_EXEC = ARM_MK_EXEC_RULE client_noise_drop_mc;;

let CLIENT_NOISE_WRITER_PUBLIC_CALL = prove
 (`!pc sp receiver state raw peer dst lr. aligned 16 sp /\ nonoverlapping(sp,368)(word pc,784)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word pc /\
            read SP s=word_add sp(word 368) /\ C_ARGUMENTS [receiver;state;raw;peer;dst] s /\ read X30 s=lr)
       (\s. read PC s=word(pc+1634324) /\ C_ARGUMENTS [receiver;raw] s /\ read X8 s=word_add sp(word 16) /\
            read X30 s=word(pc+56) /\ read SP s=sp /\ read X29 s=word_add sp(word 304) /\
            read X19 s=state /\ read X20 s=dst /\ read X21 s=receiver /\ read X22 s=peer /\ read X23 s=raw /\
            read(memory :> bytes64(word_add sp(word 312))) s=lr)
       (MAYCHANGE [PC;SP;X1;X8;X19;X20;X21;X22;X23;X29;X30] ,,
        MAYCHANGE [memory :> bytes(word_add sp(word 304),64)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN ARM_SIM_TAC CLIENT_NOISE_WRITER_EXEC (1--14) THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)));;

let CLIENT_NOISE_WRITER_PUBLIC_HASH_CALL = prove
 (`!pc sp receiver state. ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+56) /\
          read SP s=sp /\ read X21 s=receiver /\ read X19 s=state)
     (\s. read PC s=word(pc+1633672) /\ read X30 s=word(pc+84) /\ read X8 s=word_add sp(word 48) /\
          C_ARGUMENTS [receiver;word_add state(word 32);word 32;word_add sp(word 16);word 32] s)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_NOISE_WRITER_EXEC (1--7) THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)));;

let CLIENT_NOISE_WRITER_DH_CALL = prove
 (`!pc sp receiver raw peer. ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+84) /\
          read X29 s=word_add sp(word 304) /\ read X21 s=receiver /\ read X23 s=raw /\ read X22 s=peer)
     (\s. read PC s=word(pc+1633196) /\ read X30 s=word(pc+104) /\ read X8 s=word_add sp(word 224) /\
          C_ARGUMENTS [receiver;raw;peer] s)
     (MAYCHANGE [PC;X0;X1;X2;X8;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_NOISE_WRITER_EXEC (1--5) THEN
  CONV_TAC WORD_RULE);;

let CLIENT_NOISE_WRITER_HKDF_CALL = prove
 (`!pc sp receiver state. ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+196) /\
          read SP s=sp /\ read X21 s=receiver /\ read X19 s=state)
     (\s. read PC s=word(pc+784) /\ read X30 s=word(pc+220) /\
          C_ARGUMENTS [word_add sp(word 144);receiver;state;word_add sp(word 80);word 32] s)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_NOISE_WRITER_EXEC (1--6) THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)));;

let CLIENT_NOISE_WRITER_TAG_HASH_CALL = prove
 (`!pc sp receiver. ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_noise_writer_mc /\ read PC s=word(pc+276) /\
          read SP s=sp /\ read X29 s=word_add sp(word 304) /\ read X21 s=receiver)
     (\s. read PC s=word(pc+1633672) /\ read X30 s=word(pc+308) /\ read X8 s=word_add sp(word 256) /\
          C_ARGUMENTS [receiver;word_add sp(word 48);word 32;word_add sp(word 208);word 16] s)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_NOISE_WRITER_EXEC (1--8) THEN
  CONV_TAC WORD_RULE);;

let CLIENT_NOISE_WRITER_DROP = prove
 (`!pc state lr. nonoverlapping(state,64)(word pc,260) ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_noise_drop_mc /\ read PC s=word pc /\
          read X0 s=state /\ read X30 s=lr)
     (\s. read PC s=lr /\ read(memory :> bytes512 state) s=word 0)
     (MAYCHANGE [PC] ,, MAYCHANGE [memory :> bytes(state,64)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CLIENT_NOISE_DROP_EXEC (1--65) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(READ_MEMORY_SPLIT_CONV 6) THEN
  CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;
