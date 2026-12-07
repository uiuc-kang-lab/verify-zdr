(* The native generator returns an Option holding 32 fresh bytes at sp+448.
   The success branch installs NK's raw chaining key and both transcript mixes
   before the actual client writer entry. *)
let CLIENT_INITIAL_GENERATE_SOME = prove
 (`!pc sp status. aligned 16 sp /\ ~(status=word 0:byte) ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_client_initiate_mc /\
        read PC s=word(pc+276) /\ read SP s=sp /\ read(memory :> bytes8(word_add sp(word 448))) s=status)
   (\s. read PC s=word(pc+284))
   (MAYCHANGE [PC;X8] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_CLIENT_INITIATE_EXEC (1--2) THEN
  W(fun (_,goal)->let guard,_=dest_cond(lhand goal) in
    SUBGOAL_THEN(mk_neg guard) (fun nz->REWRITE_TAC[nz]) THEN
    UNDISCH_TAC `~(status=word 0:byte)` THEN BITBLAST_TAC));;

let client_initial_state_layout = new_definition
 `client_initial_state_layout ms obj state <=>
    aligned 16 ms /\ val ms+1456<2 EXP 64 /\ val obj+105<2 EXP 64 /\
    nonoverlapping(ms,1456)(obj,105) /\
    ALLPAIRS nonoverlapping [(ms,1456);(obj,105)]
       [(state,408);(word 0x384ee8,1128);(word 0x2013e0,16);(word 0x2018a0,16);
        (word 0x5f0ca0,72);(word 0x5f0cd0,8);(word 0x5f0cd8,8);(word 0x5f0ce0,8);(word 0x51372c,164);(word 0x514eb4,36);(word 0x514dd8,220);
        (word 0x514ed8,492);(word 0x51a1fc,7880);(word 0x56c2f0,188);(word 0x56c480,128);
        (word 0x22e2e0,16);(word 0x22e2f0,16);(word 0x201710,16)]`;;

let CANDIDATE_CLIENT_INITIAL_TRANSCRIPT =
  let pc=`0x384ee8` and sp=`word_add ms(word 544):int64` in
  let slot n = vsubst[mk_small_numeral n,`n:num`] `word_add sp(word n):int64` in
  let local n = vsubst[sp,`sp:int64`] (slot n) and next n = mk_comb(`word:num->int64`,mk_small_numeral(0x384ee8+n)) in
  let first=`noise_handshake_public_hash noise_nk_protocol_name binding` in
  let hash left right out a b n = SPECL [`ms:int64`;local 352;`obj:int64`;local out;local left;
       vsubst[mk_small_numeral right,`k:num`] `word_add state(word k):int64`;a;b;next n] CANDIDATE_CLIENT_INITIAL_SHA_WORDS in
  let calls=[SPECL[pc;sp;`status:byte`] CLIENT_INITIAL_GENERATE_SOME;
    SPECL[pc;sp;`state:int64`;`ephemeral:int256`] CANDIDATE_CLIENT_NAME_HASH_CALL;
    hash 848 376 880 `noise_nk_protocol_name` `binding:int256` 360;
    SPECL[pc;sp;`state:int64`] CANDIDATE_CLIENT_PEER_HASH_CALL;
    hash 880 344 480 first `peer:int256` 388;
    SPECL[pc;sp;`state:int64`;`dst:int64`] CANDIDATE_CLIENT_INITIAL_STATE_TO_WRITER] in
  let rules=[client_initial_state_layout;client_initial_sha_layout;client_initial_sha_domain;
    C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ALLPAIRS;ALL;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] @
    map fst [CANDIDATE_CLIENT_INITIATE_EXEC;CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;
             CLIENT_SHA_RESULT_EXEC;CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
  let reduce=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
  let norm th=REWRITE_RULE rules(CONV_RULE reduce(REWRITE_RULE rules th)) in
  let call n th = let th=norm th in MP_TAC th THEN
    (if is_imp(concl th) then ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE
       (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC);ALL_TAC] else ALL_TAC) THEN
     ARM_BIGSTEP_TAC CANDIDATE_CLIENT_INITIATE_EXEC ("s"^string_of_int n) THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(vsubst[sp,`sp:int64`]
    `client_initial_state_layout ms obj state /\ ~(status=word 0:byte)
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word 0x384ee8) candidate_client_initiate_mc /\
          client_initial_sha_domain (word_add sp(word 352)) obj s /\
          read PC s=word(0x384ee8+276) /\ read SP s=sp /\ read X29 s=word_add sp(word 912) /\
          read X19 s=state /\ read X21 s=dst /\ read X25 s=word_add sp(word 448) /\
          read(memory :> bytes8(word_add sp(word 448))) s=status /\
          read(memory :> bytes256(word_add sp(word 449))) s=ephemeral /\
          read(memory :> bytes256(word_add state(word 344))) s=peer /\
          read(memory :> bytes256(word_add state(word 376))) s=binding /\
          read(memory :> bytes128(word 0x2013e0)) s=word 0x435f39313535325f4b4e5f6573696f4e /\
          read(memory :> bytes128(word 0x2018a0)) s=word 0x3635324148535f796c6f506168436168)
       (\s. read PC s=word 0x3849a4 /\ read SP s=sp /\ read X30 s=word(0x384ee8+540) /\
          C_ARGUMENTS [word_add sp(word 352);word_add sp(word 448);word_add sp(word 416);word_add state(word 344);dst] s /\
          read(memory :> bytes256(word_add sp(word 448))) s=noise_nk_protocol_name /\
          read(memory :> bytes256(word_add sp(word 480))) s=
            noise_handshake_public_hash (noise_handshake_public_hash noise_nk_protocol_name binding) peer /\
          read(memory :> bytes256(word_add sp(word 416))) s=ephemeral /\
          read(memory :> bytes256(word_add state(word 344))) s=peer /\
          read(memory :> bytes256(word_add sp(word 880))) s=word 0)
       (MAYCHANGE [X18;X19;X20;X21;X22;X23;X24;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(ms,544);memory :> bytes(obj,105);memory :> bytes(word_add sp(word 416),96);
                   memory :> bytes(word_add sp(word 848),64)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC reduce THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x384ee8) candidate_client_initiate_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SHA_STREAM_CODE_IMAGE;fst CANDIDATE_CLIENT_INITIATE_EXEC] THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY (fun (n,th)->call n th) (zip(1--6) calls) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
