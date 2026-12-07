(* Requires the linked compression frame, bounded libc and sha_methods_input.
 * The current SHA object has an empty buffer; n bytes contain at least a block.
 * The compression loop's own private stack lies beneath the input frame. *)
let SHA_INPUT_EMPTY_LARGE_SUBROUTINE =
  let abi = [C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_GPRS;
             MODIFIABLE_SIMD_REGS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let args = [`pc:num`;`sp:int64`;`obj:int64`;`src:int64`;`len:int64`;`counter:int64`;
              `fp:int64`;`lr:int64`;`r22:int64`;`r21:int64`;`r20:int64`;`r19:int64`] in
  let protected =
    `aligned_bytes_loaded s (word(pc+180)) sha_input_after_compress /\
     aligned_bytes_loaded s (word(pc+200)) sha_input_blocks_return /\
     aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
     read SP s = sp /\ read X19 s = obj /\ read X20 s = word(val(len:int64) MOD 64) /\
     read X21 s = src /\ read X22 s = word_and len (word 0x7fffffffffffffc0) /\
     read (memory :> bytes64 sp) s = fp /\
     read (memory :> bytes64(word_add sp (word 8))) s = lr /\
     read (memory :> bytes64(word_add sp (word 16))) s = r22 /\
     read (memory :> bytes64(word_add sp (word 24))) s = r21 /\
     read (memory :> bytes64(word_add sp (word 32))) s = r20 /\
     read (memory :> bytes64(word_add sp (word 40))) s = r19` in
  let live extra = mk_abs(`s:armstate`,mk_conj(protected,extra)) in
  let use th =
    MP_TAC (REWRITE_RULE abi th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC (map (fun x -> CONJ (fst x) TRUTH)
      [SHA_INPUT_PREFIX_EXEC;SHA_INPUT_AFTER_COMPRESS_EXEC;SHA_INPUT_BLOCKS_RETURN_EXEC;
       CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC]) "s0" "s1"
    THEN ASM_REWRITE_TAC[] in
  let slice_mask = CONV_RULE NUM_REDUCE_CONV
      (ISPECL [`len:int64`; `6`] (CONJUNCT1 WORD_AND_MASK_WORD)) in
  prove
   (`!pc sp area obj src len counter fp lr r22 r21 r20 r19.
      (aligned 16 sp /\ aligned 16 area /\ word_add area (word 176) = sp /\
       64 <= val(len:int64) /\ val(len:int64) < 2 EXP 63 /\ val obj + 105 < 2 EXP 64 /\
       nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (sp,48) (area,176) /\
       nonoverlapping (obj,105) (area,176) /\
       ALLPAIRS nonoverlapping [(sp,48);(area,176);(obj,105)]
          [(src,val(len:int64));(word pc,220);(word(pc+180),20);(word(pc+200),20);
           (word(pc+20780),7880);(word(pc+305872),188)])
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word pc /\
            aligned_bytes_loaded s (word(pc+180)) sha_input_after_compress /\
            aligned_bytes_loaded s (word(pc+200)) sha_input_blocks_return /\
            aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
            aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
            read SP s = word_add sp (word 48) /\ C_ARGUMENTS [obj;src;len] s /\
            read X29 s = fp /\ read X30 s = lr /\ read X22 s = r22 /\ read X21 s = r21 /\
            read X20 s = r20 /\ read X19 s = r19 /\
            read (memory :> bytes8(word_add obj (word 104))) s = word 0 /\
            read (memory :> bytes64(word_add obj (word 32))) s = counter)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\
            read X29 s = fp /\ read X30 s = lr /\ read X22 s = r22 /\ read X21 s = r21 /\
            read X20 s = r20 /\ read X19 s = r19 /\
            read (memory :> bytes8(word_add obj (word 104))) s = word(val(len:int64) MOD 64))
       (MAYCHANGE [SP;X18;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(sp,48);memory :> bytes(area,176)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN REWRITE_TAC abi THEN
    ASSUME_TAC slice_mask THEN
    SUBGOAL_THEN `val(len:int64) DIV 64 < 2 EXP 58 /\ val(len:int64) MOD 64 < 64` STRIP_ASSUME_TAC THENL
      [SIMP_TAC[RDIV_LT_EQ;MOD_LT_EQ;ARITH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc+20780` (live
      `aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
       read X30 s = word(pc+180) /\ read X0 s = obj /\ read X1 s = src /\
       read X2 s = word(val(len:int64) DIV 64)`) THEN CONJ_TAC THENL
     [MP_TAC(SPECL args SHA_INPUT_EMPTY_LARGE_COMPRESS_CALL) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
        DISCH_THEN(use o REWRITE_RULE[word_ushr;ARITH])]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc+180` (mk_abs(`s:armstate`,protected)) THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`pc+20780`;`area:int64`;`obj:int64`;`src:int64`;`val(len:int64) DIV 64`;
               `word(pc+180):int64`] CANDIDATE_COMPRESS_SUBROUTINE_FRAME) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; DISCH_THEN use]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc+305872` (live
      `read X30 s = word(pc+200) /\ read X0 s = word_add obj (word 40) /\
       read X1 s = word_add src (word_and len (word 0x7fffffffffffffc0)) /\ read X2 s = word(val(len:int64) MOD 64)`)
    THEN CONJ_TAC THENL
     [use (REWRITE_RULE[GSYM ADD_ASSOC; ARITH] (SPECL [`pc+180`;`sp:int64`;`obj:int64`;`src:int64`;
         `word(val(len:int64) MOD 64):int64`;`word_and (len:int64) (word 0x7fffffffffffffc0)`]
         SHA_INPUT_REMAINDER_MEMCPY_CALL)); ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc+200` (mk_abs(`s:armstate`,protected)) THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`val(len:int64) MOD 64`;`pc+305872`;`word_add obj (word 40):int64`;
          `word_add src (word_and (len:int64) (word 0x7fffffffffffffc0)):int64`;
          `word(pc+200):int64`] CANDIDATE_MEMCPY_BOUNDED_FRAME) THEN ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_ARITH_TAC; NONOVERLAPPING_TAC]; DISCH_THEN use]; ALL_TAC] THEN
    MP_TAC(SPECL [`pc+200`;`sp:int64`;`obj:int64`;`val(len:int64) MOD 64`;`0`;
      `fp:int64`;`lr:int64`;`r22:int64`;`r21:int64`;`r20:int64`;`r19:int64`] SHA_INPUT_BLOCKS_RETURN)
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN use]);;
