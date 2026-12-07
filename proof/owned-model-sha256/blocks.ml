(* A multiple of 64 enters the external compression with no residual bytes.
   The largest positive Rust slice also keeps the high signed-size bit clear. *)
let OWNED_DIGEST_BLOCK_COUNT = prove
 (`!k. 0 < k /\ 64*k < 2 EXP 63 ==>
   64 <= val(word(64*k):int64) /\
   word_ushr (word(64*k):int64) 6 = word k /\
   word_and (word(64*k):int64) (word 0x7fffffffffffffc0) = word(64*k) /\
   word_and (word(64*k):int64) (word 63) = word 0`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `n < 2 EXP 63 ==> n < 2 EXP 64`] THEN ASM_ARITH_TAC;
    REWRITE_TAC[word_ushr;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 2 EXP 63 ==> n < 2 EXP 64`;ARITH;DIV_MULT];
    SUBGOAL_THEN `word_and (word(64*k):int64) (word 0x7fffffffffffffff) = word(64*k)` MP_TAC THENL
     [REWRITE_TAC[ARITH_RULE `0x7fffffffffffffff=2 EXP 63-1`; WORD_AND_MASK_WORD;VAL_WORD;DIMINDEX_64] THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 2 EXP 63 ==> n < 2 EXP 64`];
      REWRITE_TAC[GSYM(ARITH_RULE `2 EXP 6 * k = 64*k`);GSYM WORD_SHL_WORD] THEN CONV_TAC WORD_BLAST];
    REWRITE_TAC[GSYM(ARITH_RULE `2 EXP 6 * k = 64*k`);GSYM WORD_SHL_WORD] THEN CONV_TAC WORD_BLAST]);;

let owned_loader_frame = `MAYCHANGE [PC;SP;X0;X1;X2;X8;X9;X10;X19;X20;X21;X22;X23;X28;X29;X30] ,,
   MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,352)] ,, MAYCHANGE [events]`;;
let OWNED_DIGEST_ENTER_BLOCKS =
  prove(vsubst [mk_abs(`sp:int64`,owned_loader_frame),`fr:int64->armstate->armstate->bool`]
   `!pc sp dst src k lr. pc=0xb07e10 /\ aligned 16 sp /\ 0<k /\ 64*k < 2 EXP 63 /\
      nonoverlapping (sp,352) (word pc,356) /\ nonoverlapping (sp,352) (word 0x202d18:int64,16) /\ nonoverlapping (sp,352) (word 0x202d28:int64,16)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) owned_digest_mc /\ read PC s=word pc /\
           read SP s=word_add sp(word 352) /\ C_ARGUMENTS [dst;src;word(64*k)] s /\ read X30 s=lr /\
           read(memory :> bytes128(word 0x202d18)) s=word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
           read(memory :> bytes128(word 0x202d28)) s=word 0x5be0cd191f83d9ab9b05688c510e527f)
      (\s. read PC s=word(pc+260716) /\ read SP s=sp /\ C_ARGUMENTS [sp;src;word k] s /\
           read X30 s=word(pc+124) /\ read X19 s=dst /\ read X20 s=word 0 /\
           read X21 s=src /\ read X22 s=sp /\ read X23 s=word(64*k) /\
           read(memory :> bytes64(word_add sp(word 296))) s=lr /\
           read(memory :> bytes64(word_add sp(word 32))) s=word k /\
           sha256_state_at sp (sha256_chain sha256_standard_iv 0 0) s)
      (fr sp)`,
  BETA_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC `k:num` OWNED_DIGEST_BLOCK_COUNT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS;CONJUNCT1 sha256_chain;
    sha256_standard_iv;MAP;sha256_state_at] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  UNDISCH_THEN `pc=0xb07e10` (fun base ->
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC OWNED_DIGEST_EXEC (1--9) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rator(lhs(concl th)) = `read X8`
    then ASSUME_TAC(CONV_RULE (RAND_CONV(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))
                       (REWRITE_RULE[base] th)) else failwith "IV pointer") THEN
  SUBGOAL_THEN `read(memory :> bytes128(word_add (word 0x202d18) (word 16))) s9 = word 0x5be0cd191f83d9ab9b05688c510e527f` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ARM_STEPS_TAC OWNED_DIGEST_EXEC (10--21) THEN MEMORY_SPLIT_TAC 1 THEN MEMORY_SPLIT_TAC 2 THEN ARM_STEPS_TAC OWNED_DIGEST_EXEC (22--29) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_REDUCE_CONV) THEN TRY REFL_TAC));;
