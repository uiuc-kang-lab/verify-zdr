(* Split clears the 33-byte expansion input immediately after the last HMAC.
   The role switch then stores the output pair and the final byte stores
   retire the old chaining key and transcript hash. *)
let CANDIDATE_SPLIT_RETURN = prove
 (`!pc sp out ctx (initiator:bool) (first:int256) (second:int256) lr.
    aligned 16 sp /\ val sp + 272 < 2 EXP 64 /\
    nonoverlapping (sp,272) (word pc,600) /\ nonoverlapping (sp,272) (word(pc+237588),24) /\
    nonoverlapping (out,64) (word pc,600) /\ nonoverlapping (out,64) (sp,272) /\
    nonoverlapping (ctx,64) (word pc,600) /\ nonoverlapping (ctx,64) (sp,272) /\
    nonoverlapping (out,64) (ctx,64)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_split_mc /\ read PC s = word(pc+140) /\
           aligned_bytes_loaded s (word(pc+237588)) clear_bytes_mc /\
           read SP s = sp /\ read X19 s = ctx /\ read X20 s = out /\ read X21 s = word(bitval initiator) /\
           read X23 s = sp /\ read X24 s = word_add sp (word 32) /\ read X29 s = word_add sp (word 192) /\
           read (memory :> bytes64(word_add sp (word 200))) s = lr /\
           read (memory :> bytes256(word_add sp (word 112))) s = first /\
           read (memory :> bytes256(word_add sp (word 32))) s = second)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 272) /\
           read (memory :> bytes256 out) s = (if initiator then first else second) /\
           read (memory :> bytes256(word_add out (word 32))) s = (if initiator then second else first) /\
           read (memory :> bytes(word_add sp (word 144),33)) s = 0 /\
           read (memory :> bytes256(word_add sp (word 76))) s = word 0 /\
           read (memory :> bytes512 ctx) s = word 0)
      (MAYCHANGE [SP;X19;X20;X21;X22;X23;X24;X25;X28;X29;X30] ,,
       MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sp,272);memory :> bytes(out,64);memory :> bytes(ctx,64)])`,
  let norm = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) in
  let call th state =
    MP_TAC (norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC candidate_compress_abi THEN ARM_BIGSTEP_TAC CANDIDATE_SPLIT_EXEC state in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC candidate_compress_abi THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun sn -> ARM_VERBOSE_SUBSTEP_TAC CANDIDATE_SPLIT_EXEC
    [CONJ (fst CLEAR_BYTES_EXEC) TRUTH] sn THEN DISCARD_OLDSTATE_TAC sn THEN CLARIFY_TAC) ["s1";"s2";"s3"] THEN
  MP_TAC(SPECL [`word_add sp (word 144):int64`;`33`;`pc+237588`;`word(pc+152):int64`]
    CLEAR_BYTES_SUBROUTINE_CORRECT) THEN ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      NONOVERLAPPING_TAC];ALL_TAC] THEN
  REWRITE_TAC(C_ARGUMENTS::candidate_compress_abi) THEN ARM_BIGSTEP_TAC CANDIDATE_SPLIT_EXEC "s4" THEN
  call (SPECL [`pc:num`;`sp:int64`;`out:int64`;`initiator:bool`;`first:int256`;`second:int256`]
    CANDIDATE_SPLIT_ORDERED_KEYS) "s5" THEN
  call (SPECL [`pc:num`;`sp:int64`;`ctx:int64`;`lr:int64`] CANDIDATE_SPLIT_RETIRE_STATE) "s6" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* For an initiator the first expansion key is the send key. A responder
   receives that key. Both roles leave the chaining key and transcript zero. *)
let CANDIDATE_NOISE_SPLIT_NATIVE = prove
 (`!ms receiver obj ck out initiator (k:int256) lr.
    candidate_hkdf_split_layout ms receiver obj ck /\
    ALLPAIRS nonoverlapping [(out,64);(ck,64)] [(ms,992);(word 0xb07528,600)] /\
    nonoverlapping (out,64) (ck,64)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0xb07528) candidate_split_mc /\ read PC s = word 0xb07528 /\
           candidate_hkdf_hmac_domain receiver obj s /\ read SP s = word_add (word_add ms (word 720)) (word 272) /\
           C_ARGUMENTS [out;receiver;ck;word(bitval initiator)] s /\ read X30 s = lr /\
           read (memory :> bytes256 ck) s = k)
      (\s. read PC s = lr /\ read SP s = word_add (word_add ms (word 720)) (word 272) /\
           read (memory :> bytes256 out) s =
             (if initiator then word(FST(noise_hkdf_sha256 k [])) else word(SND(noise_hkdf_sha256 k []))) /\
           read (memory :> bytes256(word_add out (word 32))) s =
             (if initiator then word(SND(noise_hkdf_sha256 k [])) else word(FST(noise_hkdf_sha256 k []))) /\
           read (memory :> bytes(word_add (word_add ms (word 720)) (word 144),33)) s = 0 /\
           read (memory :> bytes256(word_add (word_add ms (word 720)) (word 76))) s = word 0 /\
           read (memory :> bytes512 ck) s = word 0)
      (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X28;X29;X30] ,,
       MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(ms,992);memory :> bytes(obj,105);memory :> bytes(out,64);memory :> bytes(ck,64)])`,
  let prefix = SPEC_ALL CANDIDATE_SPLIT_HKDF_NATIVE in
  let suffix = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (SPECL [`0xb07528`;`word_add ms (word 720):int64`;`out:int64`;`ck:int64`;`initiator:bool`;
            `word(FST(noise_hkdf_sha256 k [])):int256`;`word(SND(noise_hkdf_sha256 k [])):int256`;`lr:int64`]
     CANDIDATE_SPLIT_RETURN) in
  let widen th = MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(rand(concl th)) THEN
    CONJ_TAC THENL [REWRITE_TAC candidate_compress_abi THEN SUBSUMED_MAYCHANGE_TAC; ALL_TAC] in
  let bytes256_num = prove
    (`!a s. read(memory :> bytes256 a) s = word(read(memory :> bytes(a,32)) s)`,
     REWRITE_TAC[bytes256;READ_COMPONENT_COMPOSE;asword;through;read]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
  let native = MP prefix (ASSUME `candidate_hkdf_split_layout ms receiver obj ck`) in
  MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC (el 2 (snd(strip_comb(concl native)))) THEN
  CONJ_TAC THENL [REWRITE_TAC candidate_compress_abi THEN MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [widen native THEN ACCEPT_TAC native;ALL_TAC] THEN
  MP_TAC suffix THEN ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[candidate_hkdf_split_layout;ALLPAIRS;ALL] o
      check (fun th -> fst(strip_comb(concl th)) = `candidate_hkdf_split_layout`)) THEN
    REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE
      (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE
      (REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC));
    DISCH_THEN(fun th -> widen th THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
      EXISTS_TAC(el 1 (snd(strip_comb(concl th)))) THEN CONJ_TAC THENL
       [REWRITE_TAC[candidate_hkdf_hmac_domain] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[bytes256_num];
        ACCEPT_TAC th])]);;
