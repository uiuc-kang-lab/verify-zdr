(* One call to the linked public dispatcher accepts either value of the
   processor capability bit and returns the same FIPS block result. *)
let SHA512_PUBLIC_PREFIX_LOADED = REWRITE_RULE[ADD_CLAUSES]
  (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE client_sha512_scalar_mc client_sha512_dispatch_mc 0);;

let CLIENT_SHA512_PUBLIC_ONE_BLOCK = prove
 (`!ctx src sp lr caps a b c d e f g h msg.
    aligned 16 sp /\ nonoverlapping (sp,160) (ctx,64) /\ nonoverlapping (sp,160) (src,128) /\
    nonoverlapping (sp,160) (word 0x2ff200,648) /\
    nonoverlapping (sp,160) (word 0x45d480,3640) /\ nonoverlapping (sp,160) (word 0x45e2c0,2016) /\
    nonoverlapping (ctx,64) (word 0x45d480,3640) /\ nonoverlapping (ctx,64) (word 0x45e2c0,2016)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word 0x45d480) client_sha512_scalar_mc /\
         aligned_bytes_loaded s (word 0x45e2c0) client_sha512_hardware_mc /\
         read PC s=word 0x45d480 /\ read X0 s=ctx /\ read X1 s=src /\ read X2 s=word 1 /\
         read SP s=word_add sp (word 160) /\ read X30 s=lr /\
         read (memory :> bytes32(word 0x609528)) s=caps /\
         sha512_state_at ctx ((a,b,c,d),(e,f,g,h)) s /\ sha512_input_at src msg s /\
         sha512_fips_constants_at s /\ read (memory :> bytes64(word 0x2ff480)) s=word 0)
    (\s. read PC s=lr /\ read SP s=word_add sp (word 160) /\
         sha512_state_at ctx (sha512_fips_block ((a,b,c,d),(e,f,g,h)) msg) s)
    (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;
                X29;X30] ,,
     MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6;Q7;Q16;Q17;Q18;Q19;Q20;Q21;Q22;Q23;Q24;Q25;Q26;Q27;Q28;Q29] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,160);memory :> bytes(ctx,64)] ,, MAYCHANGE [events])`,
  let initial=`((a:int64,b:int64,c:int64,d:int64),(e:int64,f:int64,g:int64,h:int64))` in
  let norm th = CONV_RULE NUM_REDUCE_CONV(REWRITE_RULE[SOME_FLAGS;WORD_ADD_ASSOC_CONSTS] th) in
  let dispatcher=norm(SPECL[`0x45d480`;`ctx:int64`;`src:int64`;`word 1:int64`;`lr:int64`;`caps:int32`]
      CLIENT_SHA512_BLOCK_DISPATCH) in
  let hardware=norm(SPECL[`0x45e2c0`;`ctx:int64`;`src:int64`;`word_add sp (word 144):int64`;`lr:int64`;
      initial;`msg:num->int64`] CLIENT_SHA512_HW_ONE_BLOCK) in
  let scalar=norm(SPEC `0x45d480` CLIENT_SHA512_SCALAR_ONE_BLOCK |> SPEC_ALL) in
  let memory_rules=[aligned_bytes_loaded;bytes_loaded;sha512_state_at;sha512_input_at;
                    sha512_fips_constants_at;READ_COMPONENT_COMPOSE] in
  let execute theorem = MP_TAC theorem THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
    ARM_BIGSTEP_TAC (scalar_dispatch_size,[||]) "s2" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (word_add sp (word 144):int64)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `original=read memory s0` THEN
  SUBGOAL_THEN
   `!x:armstate. read memory x=original ==>
       aligned_bytes_loaded x (word 0x45d480) client_sha512_scalar_mc /\
       aligned_bytes_loaded x (word 0x45e2c0) client_sha512_hardware_mc /\
       sha512_state_at ctx ((a,b,c,d),(e,f,g,h)) x /\ sha512_input_at src msg x /\
       sha512_fips_constants_at x`
   (LABEL_TAC "stable") THENL
   [GEN_TAC THEN EXPAND_TAC "original" THEN DISCH_THEN(fun eq ->
      let facts=flat(map (CONJUNCTS o REWRITE_RULE memory_rules o ASSUME)
        [`aligned_bytes_loaded s0 (word 0x45d480) client_sha512_scalar_mc`;
         `aligned_bytes_loaded s0 (word 0x45e2c0) client_sha512_hardware_mc`;
         `sha512_state_at ctx ((a,b,c,d),(e,f,g,h)) s0`;
         `sha512_input_at src msg s0`;`sha512_fips_constants_at s0`]) in
      REWRITE_TAC(memory_rules @ eq::facts));
    ALL_TAC] THEN MP_TAC dispatcher THEN ARM_BIGSTEP_TAC (scalar_dispatch_size,[||]) "s1" THEN
  TRY(ASM_SIMP_TAC[SHA512_PUBLIC_PREFIX_LOADED] THEN NO_TAC) THEN
  USE_THEN "stable" (fun rule -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP (SPEC `s1:armstate` rule))) THEN
  ASM_CASES_TAC `bit 6 (caps:int32)` THEN
  POP_ASSUM(fun cap -> RULE_ASSUM_TAC(REWRITE_RULE[cap])) THENL [execute hardware;execute scalar] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
