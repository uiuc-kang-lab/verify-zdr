(* Requires bounded_memory.ml and sha_methods.ml. The short-input route calls
 * the real memcpy exactly once. The stack and SHA state disjointness below
 * protect the frame across that call; no input-method behavior is assumed. *)
let SHA_INPUT_SHORT_SUBROUTINE =
  let abi = [C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_GPRS;
             MODIFIABLE_SIMD_REGS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let preserved =
    `aligned_bytes_loaded s (word(pc + 56)) sha_input_short_return /\
     read SP s = sp /\ read X19 s = obj /\ read X20 s = word n /\ read X21 s = word pos /\
     read (memory :> bytes64 sp) s = fp /\
     read (memory :> bytes64(word_add sp (word 8))) s = lr /\
     read (memory :> bytes64(word_add sp (word 16))) s = r22 /\
     read (memory :> bytes64(word_add sp (word 24))) s = r21 /\
     read (memory :> bytes64(word_add sp (word 32))) s = r20 /\
     read (memory :> bytes64(word_add sp (word 40))) s = r19` in
  let live extra = mk_abs(`s:armstate`,mk_conj(preserved,extra)) in
  let use th =
    MP_TAC (REWRITE_RULE abi th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC (map (fun x -> CONJ (fst x) TRUTH)
      [SHA_INPUT_SHORT_CALL_EXEC;SHA_INPUT_SHORT_RETURN_EXEC;CANDIDATE_MEMCPY_EXEC]) "s0" "s1"
    THEN ASM_REWRITE_TAC[] in
  prove
   (`!pc sp obj src n pos fp lr r22 r21 r20 r19.
      aligned 16 sp /\ n + pos < 64 /\ val obj + 105 < 2 EXP 64 /\
      nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (sp,48) (src,n) /\
      nonoverlapping (obj,105) (src,n) /\
      ALLPAIRS nonoverlapping [(sp,48);(obj,105)]
        [(word pc,56);(word(pc+56),24);(word(pc+305872),188)]
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) sha_input_short_call /\ read PC s = word pc /\
            aligned_bytes_loaded s (word(pc + 56)) sha_input_short_return /\
            aligned_bytes_loaded s (word(pc + 305872)) candidate_memcpy_mc /\
            read SP s = word_add sp (word 48) /\
            C_ARGUMENTS [obj;src;word n] s /\
            read X29 s = fp /\ read X30 s = lr /\ read X22 s = r22 /\
            read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
            read (memory :> bytes8(word_add obj (word 104))) s = word pos)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\
            read X29 s = fp /\ read X30 s = lr /\ read X22 s = r22 /\ read X21 s = r21 /\
            read X20 s = r20 /\ read X19 s = r19 /\
            read (memory :> bytes8(word_add obj (word 104))) s = word(n + pos))
       (MAYCHANGE [SP; X19; X20; X21; X22; X29; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(obj,105); memory :> bytes(sp,48)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN REWRITE_TAC abi THEN
    ENSURES_SEQUENCE_TAC `pc + 305872` (live
      `aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\ read X30 s = word(pc+56) /\
       (read X0 s = word_add obj (word(40+pos)) /\ read X1 s = src /\ read X2 s = word n)`) THEN
    CONJ_TAC THENL [
      MP_TAC (SPECL [`pc:num`;`sp:int64`;`obj:int64`;`src:int64`;`n:num`;`pos:num`;
        `fp:int64`;`lr:int64`;`r22:int64`;`r21:int64`;`r20:int64`;`r19:int64`]
         SHA_INPUT_SHORT_MEMCPY_CALL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; DISCH_THEN use]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 56` (mk_abs(`s:armstate`,preserved)) THEN
    CONJ_TAC THENL [
      MP_TAC(SPECL [`n:num`;`pc+305872`;`word_add obj (word(40+pos)):int64`;`src:int64`;
                    `word(pc+56):int64`] CANDIDATE_MEMCPY_BOUNDED_FRAME) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [ASM_ARITH_TAC; NONOVERLAPPING_TAC]; DISCH_THEN use]; ALL_TAC] THEN
    MP_TAC (SPECL [`pc+56`;`sp:int64`;`obj:int64`;`n:num`;`pos:num`;
      `fp:int64`;`lr:int64`;`r22:int64`;`r21:int64`;`r20:int64`;`r19:int64`] SHA_INPUT_SHORT_RETURNS)
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN use]);;
