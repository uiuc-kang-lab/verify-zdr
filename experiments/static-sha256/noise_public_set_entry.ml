(* Snow's fixed-size copy, private-key installation and clamped multiplication
   call. The caller's two live registers and return address are spilled above
   both private and public temporaries. *)
let CANDIDATE_SNOW_SET_TO_FIXED_BASE =
  let pc=`0xb41bd0` in
  let enter=SPECL [pc;`sp:int64`;`obj:int64`;`src:int64`;`fp:int64`;`lr:int64`;`r19:int64`] CANDIDATE_SNOW_SET_COPY_CALL
  and copy=SPECL [`32`;`0xb8d220`;`sp:int64`;`src:int64`;`word(0xb41bd0+44):int64`;`val(raw:int256)`] CANDIDATE_MEMCPY_BOUNDED_COPY
  and install=SPECL [pc;`sp:int64`;`obj:int64`;`raw:int256`] CANDIDATE_SNOW_SET_PRIVATE in
  let rules=[C_ARGUMENTS;ALL;ALLPAIRS;NOISE_DH_LANES;HASH_TRANSCRIPT_READ_WORDS;VAL_EQ;SHA_STREAM_CODE_IMAGE;
    fst CANDIDATE_SNOW_SET_EXEC;fst CANDIDATE_MEMCPY_EXEC;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
    MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) o REWRITE_RULE rules in
  let invoke n th=MP_TAC(norm th) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
     ARM_BIGSTEP_TAC CANDIDATE_SNOW_SET_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  prove
   (`!sp obj src raw fp lr r19. aligned 16 sp /\ nonoverlapping (sp,128) (obj,64) /\
      nonoverlapping (sp,128) (src,32) /\
      ALLPAIRS nonoverlapping [(sp,128);(obj,64)] [(word 0xb41bd0,256);(word 0xb8d220,188)]
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word 0xb41bd0) candidate_snow_set_mc /\
         aligned_bytes_loaded s (word 0xb8d220) candidate_memcpy_mc /\
         read PC s=word 0xb41bd0 /\ read SP s=word_add sp (word 128) /\ read X29 s=fp /\
         read X30 s=lr /\ read X19 s=r19 /\ C_ARGUMENTS [obj;src;word 32] s /\ read(memory :> bytes256 src) s=raw)
    (\s. read PC s=word 0xb4555c /\ read X30 s=word(0xb41bd0+208) /\ read X19 s=obj /\
         read X29 s=word_add sp (word 96) /\ read SP s=sp /\
         read X0 s=word_add sp (word 32) /\ read X8 s=word_add sp (word 64) /\
         read(memory :> bytes256 obj) s=raw /\ read(memory :> bytes256(word_add sp (word 32))) s=raw /\
         read(memory :> bytes64(word_add sp (word 96))) s=fp /\ read(memory :> bytes64(word_add sp (word 104))) s=lr /\
         read(memory :> bytes64(word_add sp (word 112))) s=r19)
    (MAYCHANGE [SP;X19;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(sp,128);memory :> bytes(obj,32)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb41bd0) candidate_snow_set_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC rules THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    invoke "s1" enter THEN invoke "s2" copy THEN invoke "s3" install THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
