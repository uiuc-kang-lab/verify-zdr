let client_writer_fixed_entry_layout = new_definition
 `client_writer_fixed_entry_layout ms receiver obj private <=>
   aligned 16 ms /\ nonoverlapping(ms,576)(obj,64) /\
   ALLPAIRS nonoverlapping [(ms,576);(obj,64)] [(private,32);(receiver,32);(word 0x5f0c50,8);
      (word 0x3849a4,784);(word 0x5139b8,304);(word 0x514258,256);(word 0x56c2f0,188)]`;;

let CANDIDATE_CLIENT_WRITER_TO_FIXED_BASE =
 let loc n=vsubst[mk_small_numeral n,`n:num`] `word_add ms(word n):int64` in
 let raw=`raw:int256` and receiver=`receiver:int64` and priv=`private:int64` and obj=`obj:int64`
 and state=`state:int64` and dst=`dst:int64` and peer=`peer:int64` and lr=`lr:int64` in
 let steps=[SPECL[`0x3849a4`;loc 208;receiver;state;priv;peer;dst;lr]CLIENT_NOISE_WRITER_PUBLIC_CALL;
   SPECL[`0x5139b8`;loc 128;receiver;obj;priv;loc 224;raw;loc 512;`word(0x3849a4+56):int64`;state;dst;receiver;peer]CLIENT_PUBLIC_INSTALL;
   SPECL[`ms:int64`;obj;loc 128;`dalek_clamped_scalar raw`;`read X29 (s2:armstate)`;`word(0x5139b8+92):int64`;loc 224] CLIENT_SNOW_SET_TO_FIXED_BASE] in
 let rules=[client_writer_fixed_entry_layout;C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;ALL;ALLPAIRS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] @
    map fst [CLIENT_NOISE_WRITER_EXEC;CLIENT_PUBLIC_ADAPTER_EXEC;CLIENT_SNOW_SET_EXEC;CANDIDATE_MEMCPY_EXEC] in
 let red=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
 let call i t=let h=REWRITE_RULE rules(CONV_RULE red(REWRITE_RULE rules t)) in
    MP_TAC h THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
       ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC i THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
 GEN_ALL(prove(`client_writer_fixed_entry_layout ms receiver obj private
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word 0x3849a4) client_noise_writer_mc /\ aligned_bytes_loaded s (word 0x5139b8) client_public_adapter_mc /\
         aligned_bytes_loaded s (word 0x514258) client_snow_set_mc /\ aligned_bytes_loaded s (word 0x56c2f0) candidate_memcpy_mc /\
         read PC s=word 0x3849a4 /\ read SP s=word_add ms(word 576) /\ C_ARGUMENTS [receiver;state;private;peer;dst] s /\ read X30 s=lr /\
         read(memory :> bytes256 private) s=raw /\ read(memory :> bytes64(word_add receiver(word 16))) s=obj /\
         read(memory :> bytes64(word_add receiver(word 24))) s=word 0x5f0c20 /\ read(memory :> bytes64(word 0x5f0c50)) s=word 0x514258)
    (\s. read PC s=word 0x517edc /\ read X30 s=word(0x514258+208) /\ read SP s=ms /\ read X19 s=obj /\ read X29 s=word_add ms(word 96) /\
         read X0 s=word_add ms(word 32) /\ read X8 s=word_add ms(word 64) /\
         read(memory :> bytes256 obj) s=dalek_clamped_scalar raw /\ read(memory :> bytes256(word_add ms(word 32))) s=dalek_clamped_scalar raw /\
         read(memory :> bytes64(word_add ms(word 104))) s=word(0x5139b8+92) /\
         read(memory :> bytes64(word_add ms(word 168))) s=word(0x3849a4+56) /\ read(memory :> bytes64(word_add ms(word 520))) s=lr)
    (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X28;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(ms,576);memory :> bytes(obj,32)])`,
  REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC rules THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY(fun(i,t)->call ("s"^string_of_int i)t)(zip(1--3)steps) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
