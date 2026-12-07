(* Snow's empty ciphertext is a 16-byte detached tag. The libc copy for the
   zero-byte payload returns without reading or writing either buffer. *)
let snow_memcpy_mc = define_word_list "snow_memcpy_mc"
  (term_of_bytes(Bytes.sub(load_file(Sys.getenv "ZDR_CAND_MEMCPY_BIN")) 0 188));;
let SNOW_MEMCPY_EXEC = ARM_MK_EXEC_RULE snow_memcpy_mc;;

let CANDIDATE_SNOW_MEMCPY_EMPTY = prove
 (`!pc dst src lr. ensures arm
    (\s. aligned_bytes_loaded s (word pc) snow_memcpy_mc /\ read PC s = word pc /\
         read X0 s = dst /\ read X1 s = src /\ read X2 s = word 0 /\ read X30 s = lr)
    (\s. read PC s = lr /\ read X0 s = dst)
    (MAYCHANGE [PC;X4;X5] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ARM_SIM_TAC SNOW_MEMCPY_EXEC (1--12));;

let SNOW_MEMCPY_IMAGE = AEAD_FINAL_CODE_IMAGE `snow_memcpy_mc:byte list` SNOW_MEMCPY_EXEC;;

let CANDIDATE_SNOW_DECRYPT_EMPTY_ENTRY =
  let copy = SPECL [`pc+308084`;`dst:int64`;`cipher:int64`;`word(pc+104):int64`] CANDIDATE_SNOW_MEMCPY_EMPTY in
  prove
  (`!pc sp key nonce ad cipher dst cap result lr. aligned 16 sp /\
     ALLPAIRS nonoverlapping [(sp,608)] [(word pc,1156);(word(pc+308084),188)]
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) aead_noise_decrypt_mc /\ read PC s = word pc /\
            aligned_bytes_loaded s (word(pc+308084)) snow_memcpy_mc /\ read SP s = word_add sp (word 608) /\
            C_ARGUMENTS [key;nonce;ad;word 32;cipher;word 16;dst;cap] s /\ read X8 s = result /\ read X30 s = lr)
       (\s. read PC s = word(pc+104) /\ read SP s = sp /\ read X29 s = word_add sp (word 512) /\
            read X19 s = result /\ read X20 s = word 0 /\ read X21 s = dst /\ read X22 s = word 32 /\
            read X23 s = cipher /\ read X24 s = ad /\ read X25 s = key /\ read X26 s = nonce /\
            read X27 s = word_add sp (word 132) /\ read X28 s = word_add sp (word 320) /\
            read (memory :> bytes64(word_add sp (word 520))) s = lr)
       (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 512),96)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALLPAIRS;ALL;SOME_FLAGS;SNOW_MEMCPY_IMAGE] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (1--13) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `a <= 0 <=> a=0`; VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_0; MESON[] `(a=b /\ ~(b=a)) <=> F`]) THEN
    ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (14--26) THEN
    MP_TAC(REWRITE_RULE[SOME_FLAGS;SNOW_MEMCPY_IMAGE] copy) THEN ARM_BIGSTEP_TAC AEAD_NOISE_DECRYPT_EXEC "s27" THEN
    TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
(* After KeyInit returns, the wrapper erases the 32-byte one-time key and
   installs the zero cursor in the detached decrypt context. These stores
   preserve the first 56 bytes of the context, including the decoded key. *)
let CANDIDATE_SNOW_DECRYPT_EMPTY_DISPATCH = prove
 (`!pc sp ad cipher dst result. aligned 16 sp /\ nonoverlapping (sp,512) (word pc,1156) ==>
   ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_noise_decrypt_mc /\ read PC s = word(pc+564) /\
          read SP s = sp /\ read X29 s = word_add sp (word 512) /\ read X19 s = result /\ read X20 s = word 0 /\
          read X21 s = dst /\ read X22 s = word 32 /\ read X23 s = cipher /\ read X24 s = ad /\
          read X27 s = word_add sp (word 132) /\ read X28 s = word_add sp (word 320))
     (\s. read PC s = word(pc+10260) /\ read X30 s = word(pc+788) /\ read SP s = sp /\ read X19 s = result /\
          read X20 s = word 0 /\ C_ARGUMENTS [word_add sp (word 132);ad;word 32;dst;word 0;cipher] s /\
          read (memory :> bytes8(word_add sp (word 316))) s = word 0 /\
          read (memory :> bytes256(word_add sp (word 464))) s = word 0)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X8;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 188),132);memory :> bytes(word_add sp (word 368),4);
                 memory :> bytes(word_add sp (word 448),1);memory :> bytes(word_add sp (word 464),32)])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ENSURES_INIT_TAC "s0" THEN
   ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (1--42) THEN
   ABBREV_TAC `a = read(memory :> bytes8(word_add sp (word 449))) s42` THEN
   ABBREV_TAC `b = read(memory :> bytes8(word_add sp (word 450))) s42` THEN
   ABBREV_TAC `c = read(memory :> bytes8(word_add sp (word 451))) s42` THEN
   MP_TAC(READ_MEMORY_MERGE_CONV 2 `read(memory :> bytes32(word_add sp (word 448))) s42`) THEN ASM_REWRITE_TAC[] THEN
   DISCH_TAC THEN ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (43--47) THEN MEMORY_SPLIT_TAC 3 THEN MEMORY_SPLIT_TAC 4 THEN
   ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (48--56) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
   CONJ_TAC THENL [CONV_TAC WORD_BLAST; CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN
     CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]]);;
(* Convert the detached validity bit to the public Snow Result. The empty
   payload leaves every byte of the caller's output buffer unchanged. *)
let CANDIDATE_SNOW_DECRYPT_EMPTY_RESULT =
  let invoke th =
    let th = INST [`word 0:int64`,`n:int64`] (SPEC_ALL th) in
    MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ARM_BIGSTEP_TAC AEAD_NOISE_DECRYPT_EXEC "s1" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  prove
  (`!pc sp result lr ok dst n before. aligned 16 sp /\ nonoverlapping (sp,608) (word pc,1156) /\
     nonoverlapping (result,16) (word pc,1156) /\ nonoverlapping (result,16) (sp,608) /\
     nonoverlapping (dst,n) (sp,608) /\ nonoverlapping (dst,n) (result,16)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) aead_noise_decrypt_mc /\ read PC s = word(pc+788) /\
            read SP s = sp /\ read X0 s = (if ok then word 0 else word 1) /\ read X19 s = result /\ read X20 s = word 0 /\
            read (memory :> bytes64(word_add sp (word 520))) s = lr /\ read (memory :> bytes(dst,n)) s = before)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 608) /\ read (memory :> bytes(dst,n)) s = before /\
            (if ok then read (memory :> bytes8 result) s = word 0 /\ read (memory :> bytes64(word_add result (word 8))) s = word 0
             else read (memory :> bytes8 result) s = word 1 /\ read (memory :> bytes8(word_add result (word 1))) s = word 6))
       (MAYCHANGE [PC;SP;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
        MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,132);memory :> bytes(result,16)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THENL
   [invoke CANDIDATE_AEAD_NOISE_AUTH_SUCCESS;invoke CANDIDATE_AEAD_NOISE_AUTH_ERROR]);;
