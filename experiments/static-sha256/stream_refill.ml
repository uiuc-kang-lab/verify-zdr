(* An occupied buffer is filled and compressed before the input routine joins
   its common tail at offset 136. The tail may be empty when the input fills
   the buffer exactly. *)
let SHA256_REFILL_COMPRESS_IMAGE =
  GENL [`s:armstate`;`a:int64`] (REWRITE_RULE[fst CANDIDATE_COMPRESS_EXEC]
     (SPECL [`s:armstate`;`a:int64`;`candidate_compress_mc:byte list`] SHA_STREAM_CODE_IMAGE));;

let CANDIDATE_SHA256_INPUT_REFILL_PREFIX = prove
 (`!pc sp cs obj src pos k m old head rest iv counter fp lr r22 r21 r20 r19.
    aligned 16 sp /\ aligned 16 cs /\ word_add cs (word 176) = sp /\
    0 < pos /\ pos < 64 /\ pos+k = 64 /\ k+m < 2 EXP 63 /\ val obj+105 < 2 EXP 64 /\
    nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (obj,105) (cs,176) /\
    nonoverlapping (sp,48) (cs,176) /\
    ALLPAIRS nonoverlapping [(sp,48);(cs,176);(obj,105)]
       [(src,k+m);(word pc,220);(word(pc+20780),7880);(word(pc+305872),188)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word pc /\
          aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
          aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
          read SP s = word_add sp (word 48) /\ C_ARGUMENTS [obj;src;word(k+m)] s /\
          read X29 s = fp /\ read X30 s = lr /\ read X22 s = r22 /\ read X21 s = r21 /\
          read X20 s = r20 /\ read X19 s = r19 /\
          sha256_state_at obj (sha256_chain iv (old+2 EXP (8*pos)*head) 0) s /\
          read (memory :> bytes64(word_add obj (word 32))) s = counter /\
          read (memory :> bytes8(word_add obj (word 104))) s = word pos /\
          read (memory :> bytes(word_add obj (word 40),pos)) s = old /\
          read (memory :> bytes(src,k)) s = head /\
          read (memory :> bytes(word_add src (word k),m)) s = rest)
     (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word(pc+136) /\
          aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
          aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
          read SP s = sp /\ read X19 s = obj /\ read X1 s = word_add src (word k) /\ read X2 s = word m /\
          sha256_state_at obj (sha256_chain iv (old+2 EXP (8*pos)*head) 1) s /\
          read (memory :> bytes64(word_add obj (word 32))) s = word_add counter (word 1) /\
          read (memory :> bytes(word_add src (word k),m)) s = rest /\
          read (memory :> bytes64 sp) s = fp /\ read (memory :> bytes64(word_add sp (word 8))) s = lr /\
          read (memory :> bytes64(word_add sp (word 16))) s = r22 /\
          read (memory :> bytes64(word_add sp (word 24))) s = r21 /\
          read (memory :> bytes64(word_add sp (word 32))) s = r20 /\
          read (memory :> bytes64(word_add sp (word 40))) s = r19)
     (MAYCHANGE [SP;X18;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(sp,48);memory :> bytes(cs,176)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
  REWRITE_TAC(C_ARGUMENTS::SHA256_MEM_FIELDS::SHA_STREAM_MEMCPY_IMAGE::SHA256_REFILL_COMPRESS_IMAGE::candidate_compress_abi) THEN
  SUBGOAL_THEN `pos < 256 /\ k <= 64 /\ pos < 2 EXP 64 /\ k < 2 EXP 64 /\ k+m < 2 EXP 64`
   STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC SHA_INPUT_PREFIX_EXEC (1--10) THEN
  SUBGOAL_THEN `(word_zx(word_zx(word pos:byte):int32):int64) = word pos /\
                (word_zx(word pos:byte):int32) = word pos /\
                (word_zx(word pos:int64):int32) = word pos` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[WORD_ZX_WORD;DIMINDEX_64;DIMINDEX_8;DIMINDEX_32;MOD_LT;ARITH;ARITH_RULE `p < 256 ==> p < 4294967296`;ARITH_RULE `p < 256 ==> p < 18446744073709551616`];ALL_TAC] THEN
  SUBGOAL_THEN `val(word pos:int64) = pos /\ val(word(k+m):int64) = k+m /\ val(word k:int64) = k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (word 64) (word pos):int64 = word k /\
                word_sub (word (k+m)) (word k):int64 = word m /\ ~(val(word pos:int32)=0)`
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM (fun th -> if concl th = `pos+k=64` then GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [SYM th] else failwith "sum") THEN CONV_TAC WORD_RULE;
      CONV_TAC WORD_RULE;
      ASM_SIMP_TAC[VAL_WORD;DIMINDEX_32;MOD_LT;ARITH_RULE `p<256 ==> p<2 EXP 32`] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `k <= k+m` ASSUME_TAC THENL [ARITH_TAC;ALL_TAC] THEN
  ARM_STEPS_TAC SHA_INPUT_PREFIX_EXEC (11--16) THEN
  MP_TAC(SPECL [`k:num`;`pc+305872`;`word_add obj (word(40+pos)):int64`;`src:int64`;`word(pc+100):int64`;`head:num`]
    CANDIDATE_MEMCPY_BOUNDED_COPY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC(SHA_STREAM_MEMCPY_IMAGE::candidate_compress_abi) THEN ARM_BIGSTEP_TAC SHA_INPUT_PREFIX_EXEC "s17" THEN
  TRY (ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN NO_TAC) THEN
  ARM_STEPS_TAC SHA_INPUT_PREFIX_EXEC (18--24) THEN
  MP_TAC(SPECL [`pc+20780`;`cs:int64`;`obj:int64`;`word_add obj (word 40):int64`;`1`;`word(pc+128):int64`;
                `iv:num->int32`;`old+2 EXP (8*pos)*head`] CANDIDATE_SHA256_COMPRESS_BLOCKS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC(C_ARGUMENTS::SHA256_MEM_FIELDS::SHA256_REFILL_COMPRESS_IMAGE::ARITH::candidate_compress_abi) THEN
  ARM_BIGSTEP_TAC SHA_INPUT_PREFIX_EXEC "s25" THEN
  TRY (ONCE_REWRITE_TAC[GSYM(ASSUME `pos+k=64`)] THEN
      ASM_REWRITE_TAC[SHA256_BUFFER_APPEND;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN NO_TAC) THEN
  ARM_STEPS_TAC SHA_INPUT_PREFIX_EXEC (26--27) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let SHA256_REFILL_SOURCE_SPLIT = prove
 (`!src k m input s. read (memory :> bytes(src,k+m)) s = input
    ==> read (memory :> bytes(src,k)) s = input MOD 2 EXP (8*k) /\
        read (memory :> bytes(word_add src (word k),m)) s = input DIV 2 EXP (8*k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_MOD;READ_BYTES_DIV;
              ARITH_RULE `MIN (k+m) k = k`;ARITH_RULE `(k+m)-k=m`]);;

(* k input bytes fill the existing block and m further input bytes are
   consumed by the common tail. Both data parts come from one entry snapshot. *)
let CANDIDATE_SHA256_INPUT_REFILL_CORRECT =
  let head = `input MOD 2 EXP (8*k)` and rest = `input DIV 2 EXP (8*k)` in
  let block = `old + 2 EXP (8*pos) * (input MOD 2 EXP (8*k))` in
  let prefix = INST [head,`head:num`; rest,`rest:num`] (SPEC_ALL CANDIDATE_SHA256_INPUT_REFILL_PREFIX) in
  let mid = el 2 (snd(strip_comb(snd(dest_imp(concl prefix))))) in
  let tail = SPECL [`pc:num`;`sp:int64`;`cs:int64`;`obj:int64`;`word_add src (word k):int64`;`m:num`;
                    vsubst [block,`block:num`] `sha256_words (sha256_chain iv block 1)`;
                    `word_add counter (word 1):int64`;rest;`lr:int64`;`fp:int64`;`r22:int64`;
                    `r21:int64`;`r20:int64`;`r19:int64`] CANDIDATE_SHA256_INPUT_TAIL_CORRECT in
  let use th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALLPAIRS;ALL] THEN REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC ORELSE ASM_ARITH_TAC);ALL_TAC] THEN
    REWRITE_TAC(SHA256_CHAIN_INITIAL_WORDS::(CONJUNCT1 sha256_chain)::candidate_compress_abi) THEN
    MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC;REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]] in
  prove
   (`!pc sp cs obj src pos k m old input iv counter lr.
    aligned 16 sp /\ aligned 16 cs /\ word_add cs (word 176) = sp /\
    0 < pos /\ pos < 64 /\ pos+k = 64 /\ k+m < 2 EXP 63 /\ val obj+105 < 2 EXP 64 /\
    nonoverlapping (obj,105) (sp,48) /\ nonoverlapping (obj,105) (cs,176) /\
    nonoverlapping (sp,48) (cs,176) /\
    ALLPAIRS nonoverlapping [(sp,48);(cs,176);(obj,105)]
       [(src,k+m);(word pc,220);(word(pc+20780),7880);(word(pc+305872),188)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word pc /\
          aligned_bytes_loaded s (word(pc+20780)) candidate_compress_mc /\
          aligned_bytes_loaded s (word(pc+305872)) candidate_memcpy_mc /\
          read SP s = word_add sp (word 48) /\ read X30 s = lr /\ C_ARGUMENTS [obj;src;word(k+m)] s /\
          sha256_state_at obj (sha256_chain iv input 0) s /\
          read (memory :> bytes64(word_add obj (word 32))) s = counter /\
          read (memory :> bytes8(word_add obj (word 104))) s = word pos /\
          read (memory :> bytes(word_add obj (word 40),pos)) s = old /\ read (memory :> bytes(src,k+m)) s = input)
     (\s. read PC s = lr /\ read SP s = word_add sp (word 48) /\
          sha256_state_at obj
           (sha256_chain (sha256_words (sha256_chain iv (old+2 EXP (8*pos)*(input MOD 2 EXP (8*k))) 1))
                         ((input DIV 2 EXP (8*k)) MOD 2 EXP (8*(64*(m DIV 64)))) (m DIV 64)) s /\
          read (memory :> bytes64(word_add obj (word 32))) s = word_add (word_add counter (word 1)) (word(m DIV 64)) /\
          read (memory :> bytes8(word_add obj (word 104))) s = word(m MOD 64) /\
          read (memory :> bytes(word_add obj (word 40),m MOD 64)) s = (input DIV 2 EXP (8*k)) DIV 2 EXP (8*(64*(m DIV 64))))
     (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(sp,48);memory :> bytes(cs,176)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
    REWRITE_TAC candidate_compress_abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun (name,c) -> ENSURES_PRESERVED_TAC name c)
     ["r19",`X19`;"r20",`X20`;"r21",`X21`;"r22",`X22`;"fp",`X29`] THEN
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC mid THEN CONJ_TAC THENL [MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN
    CONJ_TAC THENL
     [use prefix THEN
      MP_TAC(SPECL [`src:int64`;`k:num`;`m:num`;`input:num`;`s0:armstate`] SHA256_REFILL_SOURCE_SPLIT) THEN
      ASM_REWRITE_TAC[CONJUNCT1 sha256_chain] THEN STRIP_TAC THEN ASM_REWRITE_TAC[CONJUNCT1 sha256_chain];
      use tail]);;
