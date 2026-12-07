(* Both HMAC inputs start with cursor zero. Keep the complete input method as
 * the sole hash-method code load and discharge its literal subprogram loads. *)
let CANDIDATE_SHA_INPUT_EMPTY_SUBROUTINE =
  let abi = [C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_GPRS;
             MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let saved = [`fp:int64`;`lr:int64`;`r22:int64`;`r21:int64`;`r20:int64`;`r19:int64`] in
  let segments = map sha_method_loaded ["sha_input_short_call";"sha_input_short_return";
                     "sha_input_after_compress";"sha_input_blocks_return"] in
  let use th =
    let args = snd(strip_comb(concl th)) in
    let pre,post,frame = el 1 args, el 2 args, el 3 args in
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN
    BETA_TAC THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC (WORD_VAL::abi @ segments); ALL_TAC] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
     [REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC; ACCEPT_TAC th] in
  prove
   (`!pc sp area obj src len lr.
      aligned 16 sp /\ aligned 16 area /\ word_add area (word 176) = sp /\
      val len < 2 EXP 63 /\ val obj + 105 < 2 EXP 64 /\
      nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (sp,48) (area,176) /\
      nonoverlapping (obj,105) (area,176) /\
      ALLPAIRS nonoverlapping [(sp,48);(area,176);(obj,105)]
        [(src,val len);(word pc,220);(word(pc+20780),7880);(word(pc+305872),188)]
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word pc /\
            aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
            aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
            read SP s = word_add sp (word 48) /\ read X30 s = lr /\
            C_ARGUMENTS [obj;src;len] s /\ read (memory :> bytes8(word_add obj (word 104))) s = word 0)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\
            read (memory :> bytes8(word_add obj (word 104))) s = word(val len MOD 64))
       (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(sp,48);memory :> bytes(area,176)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN REWRITE_TAC abi THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun (name,r) -> ENSURES_PRESERVED_TAC name r)
      ["fp",`X29`;"r22",`X22`;"r21",`X21`;"r20",`X20`;"r19",`X19`] THEN
    GHOST_INTRO_TAC `counter:int64` `read(memory :> bytes64(word_add obj (word 32)))` THEN
    ASM_CASES_TAC `val(len:int64) < 64` THENL
     [SUBGOAL_THEN `val(len:int64) MOD 64 = val len` ASSUME_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL ([`pc:num`;`sp:int64`;`obj:int64`;`src:int64`;`val(len:int64)`;`0`] @ saved)
        SHA_INPUT_SHORT_SUBROUTINE) THEN
      ANTS_TAC THENL [REWRITE_TAC[ALLPAIRS;ALL;ADD_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
        DISCH_THEN(use o REWRITE_RULE[ADD_CLAUSES;WORD_VAL])];
      MP_TAC(SPECL ([`pc:num`;`sp:int64`;`area:int64`;`obj:int64`;`src:int64`;`len:int64`;`counter:int64`] @ saved)
        SHA_INPUT_EMPTY_LARGE_SUBROUTINE) THEN ANTS_TAC THENL
       [REWRITE_TAC[ALLPAIRS;ALL] THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN
        REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; DISCH_THEN use]]);;
