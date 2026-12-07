(* The fixed-width client passes the destination capacity on the incoming
   stack. Its actual RELRO table supplies both Cipher::set and Cipher::decrypt. *)
let client_noise_open_mc = define_word_list "client_noise_open_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_OPEN_BIN")));;
let CLIENT_NOISE_OPEN_EXEC = ARM_MK_EXEC_RULE client_noise_open_mc;;

let client_open_images = new_definition
 `client_open_images s <=>
    aligned_bytes_loaded s (word 0x5137d0) client_noise_open_mc /\
    aligned_bytes_loaded s (word 0x514518) client_snow_cipher_set_mc /\
    read(memory :> bytes64(word 0x5f0d70)) s=word 0x514518 /\
    read(memory :> bytes64(word 0x5f0d80)) s=word 0x514534 /\
    read(memory :> bytes256(word 0x22e340)) s=word 0`;;

let CLIENT_OPEN_SET_CALL = prove
 (`!pc sp receiver obj table setter key ad tag dst lr.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,128)] [(word pc,248);(receiver,64);(table,56)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_noise_open_mc /\ read PC s=word pc /\
          read SP s=word_add sp(word 128) /\ read X30 s=lr /\
          C_ARGUMENTS [receiver;key;word 0;ad;word 32;tag;word 16;dst] s /\
          read(memory :> bytes64(word_add sp(word 128))) s=word 0 /\
          read(memory :> bytes64(word_add receiver(word 48))) s=obj /\
          read(memory :> bytes64(word_add receiver(word 56))) s=table /\
          read(memory :> bytes64(word_add table (word 32))) s=setter)
     (\s. read PC s=setter /\ read X0 s=obj /\ read X1 s=key /\ read X30 s=word(pc+76) /\
          read SP s=sp /\ read X19 s=word 16 /\ read X20 s=dst /\ read X21 s=tag /\ read X22 s=word 32 /\
          read X23 s=ad /\ read X24 s=word 0 /\ read X25 s=obj /\ read X26 s=word 0 /\
          read X27 s=table /\ read X28 s=setter /\ read X29 s=word_add sp(word 32) /\
          read(memory :> bytes64(word_add sp(word 40))) s=lr)
     (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
      MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp(word 32),96)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;C_ARGUMENTS] THEN STRIP_TAC THEN
  ARM_SIM_TAC CLIENT_NOISE_OPEN_EXEC (1--19) THEN ASM_REWRITE_TAC[]);;

let CLIENT_OPEN_DECRYPT_CALL = prove
 (`!pc sp obj table ad tag dst decrypt. ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_noise_open_mc /\ read PC s=word(pc+76) /\ read SP s=sp /\
         read X19 s=word 16 /\ read X20 s=dst /\ read X21 s=tag /\ read X22 s=word 32 /\ read X23 s=ad /\
         read X24 s=word 0 /\ read X25 s=obj /\ read X26 s=word 0 /\ read X27 s=table /\
         read(memory :> bytes64(word_add table (word 48))) s=decrypt)
    (\s. read PC s=decrypt /\ read X30 s=word(pc+120) /\ read X8 s=sp /\
         C_ARGUMENTS [obj;word 0;ad;word 32;tag;word 16;dst;word 0] s)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC CLIENT_NOISE_OPEN_EXEC (1--11) THEN
  CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let CLIENT_OPEN_RETIRE_CALL = prove
 (`!pc obj. pc=0x5137d0 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_noise_open_mc /\ read PC s=word(pc+120) /\
         read X25 s=obj /\ read X28 s=word 0x514518)
    (\s. read PC s=word 0x514518 /\ read X30 s=word(pc+136) /\ read X0 s=obj /\ read X1 s=word 0x22e340)
    (MAYCHANGE [PC;X0;X1;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun pc->ARM_SIM_TAC CLIENT_NOISE_OPEN_EXEC (1--4) THEN REWRITE_TAC[pc] THEN
     CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV))));;

let CLIENT_OPEN_RESULT = prove
 (`!pc sp lr ok. aligned 16 sp /\ nonoverlapping(sp,128)(word pc,248) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_noise_open_mc /\ read PC s=word(pc+136) /\
         read SP s=sp /\ read X19 s=word 16 /\ read X29 s=word_add sp(word 32) /\
         read(memory :> bytes64(word_add sp(word 40))) s=lr /\
         (if ok then read(memory :> bytes8 sp) s=word 0 /\ read(memory :> bytes64(word_add sp(word 8))) s=word 0
          else read(memory :> bytes8 sp) s=word 1 /\ read(memory :> bytes8(word_add sp(word 1))) s=word 6))
    (\s. read PC s=lr /\ read SP s=word_add sp(word 128) /\ read X0 s=word(bitval ok) /\ (ok ==> read X1 s=word 0))
    (MAYCHANGE [PC;SP;X0;X1;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp(word 16),16)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN ASM_CASES_TAC `ok:bool` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THENL
  [ARM_SIM_TAC CLIENT_NOISE_OPEN_EXEC (1--17); ARM_SIM_TAC CLIENT_NOISE_OPEN_EXEC (1--12)]);;

let client_open_rules =
 [C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;fst CLIENT_NOISE_OPEN_EXEC;fst CLIENT_SNOW_CIPHER_SET_EXEC;
  SOME_FLAGS;ALLPAIRS;ALL;client_open_images;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD];;

let client_open_start =
  REPEAT GEN_TAC THEN REWRITE_TAC client_open_rules THEN CONV_TAC client_seal_red THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x5137d0) client_noise_open_mc` ASSUME_TAC THENL
  [ASM_REWRITE_TAC client_open_rules THEN CONV_TAC client_seal_red THEN ASM_REWRITE_TAC[];ALL_TAC];;

let client_open_invoke n t =
 let th=REWRITE_RULE client_open_rules(CONV_RULE client_seal_red(REWRITE_RULE client_open_rules t)) in
 MP_TAC th THEN (if is_imp(concl th) then ANTS_TAC THENL
 [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] else ALL_TAC) THEN
 ARM_BIGSTEP_TAC CLIENT_NOISE_OPEN_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC);;

let CANDIDATE_CLIENT_OPEN_INSTALL_AND_DISPATCH =
 let set=SPECL[`0x514518`;`obj:int64`;`key:int64`;`k:int256`;`word 0x51381c:int64`] CLIENT_SNOW_CIPHER_SET in
 prove
 (`!sp receiver obj key k ad tag dst lr.
    aligned 16 sp /\ nonoverlapping(sp,128)(obj,32) /\
    ALLPAIRS nonoverlapping [(sp,128);(obj,32)]
      [(word 0x5137d0,248);(word 0x514518,12);(receiver,64);(key,32);(word 0x5f0d50,56);(word 0x5f0d70,8);(word 0x5f0d80,8);(word 0x22e340,32)]
    ==> ensures arm
     (\s. client_open_images s /\ read PC s=word 0x5137d0 /\ read SP s=word_add sp(word 128) /\
          read X30 s=lr /\ C_ARGUMENTS [receiver;key;word 0;ad;word 32;tag;word 16;dst] s /\
          read(memory :> bytes64(word_add sp(word 128))) s=word 0 /\
          read(memory :> bytes64(word_add receiver(word 48))) s=obj /\
          read(memory :> bytes64(word_add receiver(word 56))) s=word 0x5f0d50 /\
          read(memory :> bytes256 key) s=k)
     (\s. client_open_images s /\ read PC s=word 0x514534 /\ read SP s=sp /\ read X30 s=word 0x513848 /\
          C_ARGUMENTS [obj;word 0;ad;word 32;tag;word 16;dst;word 0] s /\ read X8 s=sp /\
          read(memory :> bytes256 obj) s=k /\ read(memory :> bytes64(word_add sp(word 40))) s=lr /\
          read X19 s=word 16 /\ read X25 s=obj /\ read X28 s=word 0x514518 /\ read X29 s=word_add sp(word 32))
     (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
      MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,128);memory :> bytes(obj,32)])`,
   client_open_start THEN client_open_invoke "s1" (SPECL[`0x5137d0`;`sp:int64`;`receiver:int64`;`obj:int64`;`word 0x5f0d50:int64`;`word 0x514518:int64`;`key:int64`;
     `ad:int64`;`tag:int64`;`dst:int64`;`lr:int64`] CLIENT_OPEN_SET_CALL) THEN client_open_invoke "s2" set THEN
   client_open_invoke "s3" (SPECL[`0x5137d0`;`sp:int64`;`obj:int64`;`word 0x5f0d50:int64`;`ad:int64`;`tag:int64`;`dst:int64`;`word 0x514534:int64`] CLIENT_OPEN_DECRYPT_CALL) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_CLIENT_OPEN_RETIRE_AND_VERDICT =
 let set=SPECL[`0x514518`;`obj:int64`;`word 0x22e340:int64`;`word 0:int256`;`word 0x513858:int64`] CLIENT_SNOW_CIPHER_SET in
 prove
 (`!sp obj lr ok. aligned 16 sp /\ nonoverlapping(sp,128)(obj,32) /\
    ALLPAIRS nonoverlapping [(sp,128);(obj,32)] [(word 0x5137d0,248);(word 0x514518,12);(word 0x22e340,32)]
    ==> ensures arm
     (\s. client_open_images s /\ read PC s=word 0x513848 /\ read SP s=sp /\ read X25 s=obj /\
          read X28 s=word 0x514518 /\ read X19 s=word 16 /\ read X29 s=word_add sp(word 32) /\
          read(memory :> bytes64(word_add sp(word 40))) s=lr /\
          (if ok then read(memory :> bytes8 sp) s=word 0 /\ read(memory :> bytes64(word_add sp(word 8))) s=word 0
           else read(memory :> bytes8 sp) s=word 1 /\ read(memory :> bytes8(word_add sp(word 1))) s=word 6))
     (\s. read PC s=lr /\ read SP s=word_add sp(word 128) /\ read X0 s=word(bitval ok) /\ (ok ==> read X1 s=word 0) /\
          read(memory :> bytes256 obj) s=word 0)
     (MAYCHANGE [PC;SP;X0;X1;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
      MAYCHANGE [Q0;Q1] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(sp,128);memory :> bytes(obj,32)])`,
   client_open_start THEN client_open_invoke "s1" (SPECL[`0x5137d0`;`obj:int64`] CLIENT_OPEN_RETIRE_CALL) THEN
   client_open_invoke "s2" set THEN client_open_invoke "s3" (SPECL[`0x5137d0`;`sp:int64`;`lr:int64`;`ok:bool`] CLIENT_OPEN_RESULT) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
