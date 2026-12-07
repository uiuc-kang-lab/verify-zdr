(* Carry arbitrary payload and AAD lengths from the Snow wrapper to the real detached authenticator. *)
let CANDIDATE_SNOW_TRANSPORT_DETACHED_DISPATCH =
  let half128 = el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)
  and half64 = el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT) in
  let split rule = REWRITE_RULE[rule;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let reduce = NUM_REDUCE_CONV THENC DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV in
  prove
 (`!pc sp ad alen cipher n dst result sigma lo hi nonce prefix previous. aligned 16 sp /\ nonoverlapping (sp,512) (word pc,1156) ==>
   ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_noise_decrypt_mc /\ read PC s = word(pc+564) /\
          read SP s = sp /\ read X29 s = word_add sp (word 512) /\ read X19 s = result /\ read X20 s = n /\
          read X21 s = dst /\ read X22 s = alen /\ read X23 s = cipher /\ read X24 s = ad /\
          read X27 s = word_add sp (word 132) /\ read X28 s = word_add sp (word 320) /\
          read(memory :> bytes128(word_add sp (word 320))) s = sigma /\
          read(memory :> bytes128(word_add sp (word 336))) s = lo /\
          read(memory :> bytes128(word_add sp (word 352))) s = hi /\
          read(memory :> bytes128(word_add sp (word 368))) s =
             word_join (nonce:int64) (word_join (prefix:int32) (previous:int32):int64))
     (\s. read PC s = word(pc+10260) /\ read X30 s = word(pc+788) /\ read SP s = sp /\ read X19 s = result /\
          read X20 s = n /\ C_ARGUMENTS [word_add sp (word 132);ad;alen;dst;n;word_add cipher n] s /\
          read(memory :> bytes128(word_add sp (word 188))) s = sigma /\
          read(memory :> bytes128(word_add sp (word 204))) s = lo /\
          read(memory :> bytes128(word_add sp (word 220))) s = hi /\
          read(memory :> bytes128(word_add sp (word 236))) s =
            word_join nonce (word_join prefix (word 1:int32):int64) /\
          read (memory :> bytes8(word_add sp (word 316))) s = word 0 /\
          read (memory :> bytes256(word_add sp (word 464))) s = word 0)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X8;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 188),132);memory :> bytes(word_add sp (word 368),4);
                 memory :> bytes(word_add sp (word 448),1);memory :> bytes(word_add sp (word 464),32)])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN     REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && is_comb(rhs(concl th)) &&
                            fst(strip_comb(rhs(concl th))) = `word_join:int64->int64->int128`
      then let lo,hi = CONJ_PAIR(CONV_RULE reduce (split half128 th)) in
           ASSUME_TAC hi THEN STRIP_ASSUME_TAC(CONV_RULE reduce (split half64 lo))
      else failwith "last ChaCha state words") THEN
    ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (1--40) THEN
    SUBGOAL_THEN `read (memory :> bytes128(word_add sp (word 368))) s40 =
                     word_join (nonce:int64) (word_join (prefix:int32) (word 1:int32):int64)` ASSUME_TAC THENL
     [REWRITE_TAC[half128;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[half64;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
   ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (41--42) THEN
   ABBREV_TAC `a = read(memory :> bytes8(word_add sp (word 449))) s42` THEN
   ABBREV_TAC `b = read(memory :> bytes8(word_add sp (word 450))) s42` THEN
   ABBREV_TAC `c = read(memory :> bytes8(word_add sp (word 451))) s42` THEN
   MP_TAC(READ_MEMORY_MERGE_CONV 2 `read(memory :> bytes32(word_add sp (word 448))) s42`) THEN ASM_REWRITE_TAC[] THEN
   DISCH_TAC THEN ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (43--47) THEN MEMORY_SPLIT_TAC 3 THEN MEMORY_SPLIT_TAC 4 THEN
   ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (48--56) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
   CONJ_TAC THENL [CONV_TAC WORD_BLAST; CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN
     CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]]);;

let snow_open_saved = map (fun (reg,off) ->
  reg,mk_var("saved"^fst(dest_const reg),`:int64`),mk_small_numeral off)
  [`X19`,600;`X20`,592;`X21`,584;`X22`,576;`X23`,568;`X24`,560;
   `X25`,552;`X26`,544;`X27`,536;`X28`,528;`X29`,512];;

let snow_open_registers =
  list_mk_conj(map (fun (reg,value,_) ->
    vsubst[reg,`r:(armstate,int64)component`;value,`v:int64`] `read (r:(armstate,int64)component) s = v`)
    snow_open_saved);;

let snow_open_slots base =
  list_mk_conj(map (fun (_,value,offset) ->
    vsubst[base,`base:int64`;offset,`n:num`;value,`v:int64`]
      `read (memory :> bytes64(word_add base (word n))) s = (v:int64)`) snow_open_saved);;


let CANDIDATE_SNOW_TRANSPORT_RETURN =
  let goal=vsubst [mk_abs(`s:armstate`,snow_open_registers),`regs:armstate->bool`; mk_abs(`s:armstate`,snow_open_slots `sp:int64`),`slots:armstate->bool`]
   ` aligned 16 sp /\ nonoverlapping (sp,608) (word pc,1156) /\
     nonoverlapping (result,16) (word pc,1156) /\ nonoverlapping (result,16) (sp,608) /\
     nonoverlapping (dst,n) (sp,608) /\ nonoverlapping (dst,n) (result,16)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) aead_noise_decrypt_mc /\ read PC s = word(pc+788) /\
            read SP s = sp /\ read X0 s = (if ok then word 0 else word 1) /\ read X19 s = result /\ read X20 s = payload /\
            read (memory :> bytes64(word_add sp (word 520))) s = lr /\ read (memory :> bytes(dst,n)) s = before /\ slots s)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 608) /\ regs s /\ read (memory :> bytes(dst,n)) s = before /\
            (if ok then read (memory :> bytes8 result) s = word 0 /\ read (memory :> bytes64(word_add result (word 8))) s = payload
             else read (memory :> bytes8 result) s = word 1 /\ read (memory :> bytes8(word_add result (word 1))) s = word 6))
       (MAYCHANGE [PC;SP;X8;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
        MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,132);memory :> bytes(result,16)])` in
  GEN_ALL(prove(goal,BETA_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THENL
   [ARM_SIM_TAC AEAD_NOISE_DECRYPT_EXEC (1--44); ARM_SIM_TAC AEAD_NOISE_DECRYPT_EXEC (1--46)] THEN
   CONV_TAC WORD_RULE));;

(* Original public ABI through the real memcpy call. The wire's 16-byte tag
   remains beyond the copied range, and X23 retains the original wire base. *)
let CANDIDATE_SNOW_TRANSPORT_COPY_ARGUMENTS =
  let goal=vsubst [mk_abs(`s:armstate`,snow_open_registers),`regs:armstate->bool`;
                   mk_abs(`s:armstate`,snow_open_slots `sp:int64`),`slots:armstate->bool`]
   `aligned 16 sp /\ n+16<2 EXP 64 /\ n<=val(cap:int64) /\
     nonoverlapping (sp,608) (word pc,1156)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_noise_decrypt_mc /\ read PC s=word pc /\
           read SP s=word_add sp (word 608) /\ regs s /\ read X30 s=lr /\ read X8 s=result /\
           C_ARGUMENTS [key;nonce;ad;alen;cipher;word(n+16);dst;cap] s)
      (\s. read PC s=word(pc+308084) /\ read X30 s=word(pc+104) /\ read SP s=sp /\
           read X29 s=word_add sp (word 512) /\ read X19 s=result /\ read X20 s=word n /\
           read X21 s=dst /\ read X22 s=alen /\ read X23 s=cipher /\ read X24 s=ad /\
           read X25 s=key /\ read X26 s=nonce /\ read X27 s=word_add sp (word 132) /\
           read X28 s=word_add sp (word 320) /\ slots s /\
           read (memory :> bytes64(word_add sp (word 520))) s=lr /\
           C_ARGUMENTS [dst;cipher;word n] s)
      (MAYCHANGE[PC;SP;X0;X1;X2;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE[events] ,, MAYCHANGE[memory :> bytes(word_add sp (word 512),96)])` in
  GEN_ALL(prove(goal,BETA_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `val(word(n+16):int64)=n+16 /\ val(word n:int64)=n` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `n+16<e ==> n<e`];ALL_TAC] THEN
    SUBGOAL_THEN `word_sub (word (n+16):int64) (word 16)=word n` ASSUME_TAC THENL [CONV_TAC WORD_RULE;ALL_TAC] THEN
    SUBGOAL_THEN `~(15<=n+16 /\ ~(val(word_sub (word(n+16):int64) (word 15))=0)) <=> F`
     ASSUME_TAC THENL [REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
       ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT] THEN ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `~(val(cap:int64)<=n /\ ~(val(word_sub (word n:int64) cap)=0))` ASSUME_TAC THENL
     [ASM_CASES_TAC `n=val(cap:int64)` THEN ASM_REWRITE_TAC[WORD_VAL;WORD_SUB_REFL;VAL_WORD_0] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (1--26) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE));;
