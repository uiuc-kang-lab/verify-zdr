(* Transfer of the compression state and marker for a zero-length remainder. *)
let OWNED_DIGEST_ZERO_MARK =
  prove(vsubst [mk_abs(`sp:int64`,subst [`memory :> bytes(word_add sp(word 104),120)`,`memory :> bytes(sp,352)`] owned_loader_frame),`fr:int64->armstate->armstate->bool`]
   `!pc sp dst k v. aligned 16 sp /\ nonoverlapping(sp,352)(word pc,356)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) owned_digest_mc /\ read PC s=word(pc+140) /\
           read SP s=sp /\ read X19 s=dst /\ read X20 s=word 0 /\
           read(memory :> bytes64(word_add sp(word 32))) s=word k /\ sha256_state_at sp v s)
      (\s. read PC s=word(pc+546208) /\ read X30 s=word(pc+240) /\ read SP s=sp /\
           C_ARGUMENTS [word_add sp(word 153);word 0;word 63] s /\
           read X19 s=dst /\ read X20 s=word_add sp(word 152) /\ read X22 s=word 0 /\
           read X21 s=word_bytereverse(word(512*k)) /\
           read(memory :> bytes8(word_add sp(word 152))) s=word 128 /\
           sha256_state_at (word_add sp(word 112)) v s)
       (fr sp)`,
  BETA_TAC THEN REWRITE_TAC[FORALL_PAIR_THM;C_ARGUMENTS;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `counter_tail:int64` `read(memory :> bytes64(word_add sp(word 40)))` THEN
  MAP_EVERY (fun n ->
    let offset=mk_small_numeral n in
    GHOST_INTRO_TAC (mk_var("old"^string_of_int n,`:byte`))
      (vsubst [offset,`i:num`] `read(memory :> bytes8(word_add sp(word i)))`))
    (subtract (96--111) [104]) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[sha256_pack4] o MATCH_MP SHA256_STATE_PACKED) THEN
  MP_TAC(READ_MEMORY_MERGE_CONV 1 `read(memory :> bytes128(word_add sp(word 32))) s0`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ARM_STEPS_TAC OWNED_DIGEST_EXEC (1--7) THEN MEMORY_SPLIT_TAC 1 THEN
  MP_TAC(READ_MEMORY_MERGE_CONV 4 `read(memory :> bytes128(word_add sp(word 96))) s7`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ARM_STEPS_TAC OWNED_DIGEST_EXEC (8--11) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) =
       `read(memory :> bytes128(word_add sp(word 208))) s11`
    then STRIP_ASSUME_TAC(CONV_RULE (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV THENC WORD_REDUCE_CONV)
           (CONV_RULE (READ_MEMORY_SPLIT_CONV 4) th)) else failwith "copied cursor") THEN
  ARM_STEPS_TAC OWNED_DIGEST_EXEC (12--18) THEN MEMORY_SPLIT_TAC 1 THEN MEMORY_SPLIT_TAC 2 THEN
  ARM_STEPS_TAC OWNED_DIGEST_EXEC (19--25) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[sha256_state_at;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REWRITE_TAC[WORD_SHL_WORD;ARITH]);;
