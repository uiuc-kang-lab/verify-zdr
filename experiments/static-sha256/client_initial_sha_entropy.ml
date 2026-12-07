(* OsRng::try_fill_bytes ends with status 255 for a filled buffer. The
   generator returns the actual bytes and the Some discriminant to initiate. *)
let client_entropy_generate_mc = define_word_list "client_entropy_generate_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_GENERATE_BIN")));;
let CLIENT_ENTROPY_GENERATE_EXEC = ARM_MK_EXEC_RULE client_entropy_generate_mc;;

let CLIENT_GENERATE_OSRNG_CALL = prove
 (`!pc sp receiver rng output fp lr r19.
    aligned 16 sp /\
    ALLPAIRS nonoverlapping [(sp,64)] [(word pc,244);(receiver,16);(word 0x5f0c98,8)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_entropy_generate_mc /\ read PC s=word pc /\
          read SP s=word_add sp(word 64) /\ read X0 s=receiver /\ read X8 s=output /\
          read X29 s=fp /\ read X30 s=lr /\ read X19 s=r19 /\
          read(memory :> bytes64 receiver) s=rng /\ read(memory :> bytes64(word_add receiver(word 8))) s=word 0x5f0c80 /\
          read(memory :> bytes64(word 0x5f0c98)) s=word 0x513f08)
     (\s. read PC s=word 0x513f08 /\ read X30 s=word(pc+48) /\ read SP s=sp /\
          C_ARGUMENTS [rng;sp;word 32] s /\ read X19 s=output /\
          read(memory :> bytes256 sp) s=word 0 /\ read(memory :> bytes64(word_add sp(word 32))) s=fp /\
          read(memory :> bytes64(word_add sp(word 40))) s=lr /\ read(memory :> bytes64(word_add sp(word 48))) s=r19)
     (MAYCHANGE [PC;SP;X0;X1;X2;X8;X19;X29;X30] ,, MAYCHANGE [Q0] ,,
      MAYCHANGE [memory :> bytes(sp,64)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALLPAIRS;ALL;CONJUNCT1 READ_MEMORY_BYTESIZED_UNSPLIT] THEN
  STRIP_TAC THEN ARM_SIM_TAC CLIENT_ENTROPY_GENERATE_EXEC (1--12) THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV));;

let CLIENT_GENERATE_SUCCESS = prove
 (`!pc sp output seed fp lr r19. aligned 16 sp /\ nonoverlapping(output,33)(sp,64) /\
    nonoverlapping(output,33)(word pc,244)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_entropy_generate_mc /\ read PC s=word(pc+48) /\ read X0 s=word 255 /\
          read SP s=sp /\ read X19 s=output /\ read(memory :> bytes256 sp) s=seed /\
          read(memory :> bytes64(word_add sp(word 32))) s=fp /\ read(memory :> bytes64(word_add sp(word 40))) s=lr /\
          read(memory :> bytes64(word_add sp(word 48))) s=r19)
     (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 64) /\ read X19 s=r19 /\ read X29 s=fp /\
          read(memory :> bytes8 output) s=word 1 /\ read(memory :> bytes256(word_add output(word 1))) s=seed /\
          read(memory :> bytes256 sp) s=seed)
     (MAYCHANGE [PC;SP;X8;X19;X29;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(output,33)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS;CONJUNCT1 READ_MEMORY_BYTESIZED_UNSPLIT;WORD_ADD_ASSOC_CONSTS] THEN
  STRIP_TAC THEN ARM_SIM_TAC CLIENT_ENTROPY_GENERATE_EXEC (1--12) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let CLIENT_GENERATE_FAILURE = prove
 (`!pc sp output fp lr r19. aligned 16 sp /\ nonoverlapping(output,33)(sp,64) /\
    ALLPAIRS nonoverlapping [(sp,64);(output,33)] [(word pc,244)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_entropy_generate_mc /\ read PC s=word(pc+48) /\ read X0 s=word 7 /\
          read SP s=sp /\ read X19 s=output /\ read(memory :> bytes64(word_add sp(word 32))) s=fp /\
          read(memory :> bytes64(word_add sp(word 40))) s=lr /\ read(memory :> bytes64(word_add sp(word 48))) s=r19)
     (\s. read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 64) /\ read X19 s=r19 /\
          read X29 s=fp /\ read(memory :> bytes8 output) s=word 0 /\ read(memory :> bytes256 sp) s=word 0)
     (MAYCHANGE [PC;SP;X8;X19;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,32);memory :> bytes(output,1)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN STRIP_TAC THEN
  ARM_SIM_TAC CLIENT_ENTROPY_GENERATE_EXEC (1--40) THEN CONV_TAC(READ_MEMORY_SPLIT_CONV 5) THEN
  ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)));;

(* Initiate takes ownership of the primitive trait objects from its ready
   state and calls generate with the original context and output slot. *)
let CLIENT_INITIAL_READY_GENERATE_CALL = prove
 (`!pc sp state ret dst meta a b c d.
    aligned 16 sp /\ word_subword meta (24,8):byte=word 2 /\
    nonoverlapping(sp,992)(state,408) /\ ALLPAIRS nonoverlapping [(sp,992);(state,344)] [(word pc,1128)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_client_initiate_mc /\ read PC s=word pc /\
          read SP s=word_add sp(word 992) /\ read X0 s=ret /\ read X1 s=state /\ read X2 s=dst /\
          read(memory :> bytes64(word_add state(word 336))) s=meta /\
          read(memory :> bytes128 state) s=a /\ read(memory :> bytes128(word_add state(word 16))) s=b /\
          read(memory :> bytes128(word_add state(word 32))) s=c /\ read(memory :> bytes128(word_add state(word 48))) s=d)
     (\s. read PC s=word(pc+1633280) /\ read SP s=sp /\ read X30 s=word(pc+276) /\ read X8 s=word_add sp(word 448) /\
          read X0 s=word_add sp(word 352) /\ read X19 s=state /\ read X20 s=ret /\ read X21 s=dst /\
          read X25 s=word_add sp(word 448) /\ read X29 s=word_add sp(word 912) /\
          read(memory :> bytes128(word_add sp(word 352))) s=a /\ read(memory :> bytes128(word_add sp(word 368))) s=b /\
          read(memory :> bytes128(word_add sp(word 384))) s=c /\ read(memory :> bytes128(word_add sp(word 400))) s=d)
     (MAYCHANGE [PC;SP;X0;X8;X9;X19;X20;X21;X22;X23;X25;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,992);memory :> bytes(word_add state(word 128),216)] ,,
      MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (BITBLAST_RULE
    `word_subword (m:int64) (24,8):byte=word 2 ==>
      ~(word_and (word_zx(word_ushr m 24):int32) (word 254)=word 0) /\
      word_and (word_sub (word_zx(word_ushr m 24):int32) (word 2)) (word 255)=word 0`)) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_CLIENT_INITIATE_EXEC (1--29) THEN
  SUBGOAL_THEN `read X8 s29=word 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0] THEN REWRITE_TAC[VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[WORD_ZX_ZX;WORD_ZX_TRIVIAL;DIMINDEX_32;DIMINDEX_64;ARITH;WORD_ZX_0] THEN
    UNDISCH_TAC `word_subword (meta:int64) (24,8):byte=word 2` THEN BITBLAST_TAC;ALL_TAC] THEN
  DISCARD_ASSUMPTIONS_TAC(fun th->let t=concl th in is_eq t && lhs t=`read X8 s29` && rhs t<>`word 0:int64`) THEN
  ARM_STEPS_TAC CANDIDATE_CLIENT_INITIATE_EXEC (30--69) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)));;

let CLIENT_INITIAL_TRAIT_PAIR = prove
 (`!p (lo:int64) (hi:int64) s.
     read(memory :> bytes128 p) s=word_join hi lo <=>
     read(memory :> bytes64 p) s=lo /\ read(memory :> bytes64(word_add p(word 8))) s=hi`,
  REPEAT GEN_TAC THEN REWRITE_TAC[el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[BITBLAST_RULE `!a b c d. (word_join (a:int64) (b:int64):int128)=word_join (c:int64) (d:int64) <=> b=d /\ a=c`]);;

let CANDIDATE_CLIENT_INITIAL_READY_OSRNG_CALL =
 let at n=vsubst[mk_small_numeral n,`n:num`] `word_add ms(word n):int64` in
 let pc=`0x384ee8` and gen=`0x513ae8` in
 let calls=[SPECL[pc;at 64;`state:int64`;`ret:int64`;`dst:int64`;`meta:int64`;
                   `word_join (word 0x5f0c80:int64) (rng:int64):int128`;`b:int128`;`c:int128`;`d:int128`]
             CLIENT_INITIAL_READY_GENERATE_CALL;
           SPECL[gen;`ms:int64`;at 416;`rng:int64`;at 512;at 976;`word(0x384ee8+276):int64`;`state:int64`]
             CLIENT_GENERATE_OSRNG_CALL] in
 let lens=map fst [CANDIDATE_CLIENT_INITIATE_EXEC;CLIENT_ENTROPY_GENERATE_EXEC] in
 let rules=[C_ARGUMENTS;ALLPAIRS;ALL;CLIENT_INITIAL_TRAIT_PAIR;SHA_STREAM_CODE_IMAGE;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]@lens in
 let red=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
 let norm th=REWRITE_RULE rules(CONV_RULE red(REWRITE_RULE rules th)) in
 let call n th=MP_TAC(norm th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ARM_BIGSTEP_TAC CANDIDATE_CLIENT_INITIATE_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
 prove
  (`!ms state ret dst rng meta b c d. aligned 16 ms /\ word_subword meta (24,8):byte=word 2 /\
     nonoverlapping(ms,1056)(state,408) /\ ALLPAIRS nonoverlapping [(ms,1056);(word_add state(word 128),216)]
       [(word 0x384ee8,1128);(word 0x513ae8,244);(word 0x5f0c98,8)] /\
     nonoverlapping(state,344)(word 0x384ee8,1128)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0x384ee8) candidate_client_initiate_mc /\
           aligned_bytes_loaded s (word 0x513ae8) client_entropy_generate_mc /\
           read PC s=word 0x384ee8 /\ read SP s=word_add ms(word 1056) /\
           read X0 s=ret /\ read X1 s=state /\ read X2 s=dst /\
           read(memory :> bytes64 state) s=rng /\ read(memory :> bytes64(word_add state(word 8))) s=word 0x5f0c80 /\
           read(memory :> bytes128(word_add state(word 16))) s=b /\ read(memory :> bytes128(word_add state(word 32))) s=c /\
           read(memory :> bytes128(word_add state(word 48))) s=d /\ read(memory :> bytes64(word_add state(word 336))) s=meta /\
           read(memory :> bytes64(word 0x5f0c98)) s=word 0x513f08)
      (\s. read PC s=word 0x513f08 /\ read SP s=ms /\ read X30 s=word(0x513ae8+48) /\
           C_ARGUMENTS [rng;ms;word 32] s /\ read X19 s=word_add ms(word 512) /\
           read X21 s=dst /\ read X25 s=word_add ms(word 512) /\ read(memory :> bytes256 ms) s=word 0 /\
           read(memory :> bytes64(word_add ms(word 32))) s=word_add ms(word 976) /\
           read(memory :> bytes64(word_add ms(word 40))) s=word(0x384ee8+276) /\
           read(memory :> bytes64(word_add ms(word 48))) s=state /\
           read(memory :> bytes128(word_add ms(word 432))) s=b /\ read(memory :> bytes128(word_add ms(word 448))) s=c /\
           read(memory :> bytes128(word_add ms(word 464))) s=d)
      (MAYCHANGE [PC;SP;X0;X1;X2;X8;X9;X19;X20;X21;X22;X23;X25;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(ms,1056);memory :> bytes(word_add state(word 128),216)] ,,
       MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x384ee8) candidate_client_initiate_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC(SHA_STREAM_CODE_IMAGE::lens) THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   call "s1" (hd calls) THEN call "s2" (el 1 calls) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_CLIENT_ENTROPY_TO_WRITER =
  let at n=vsubst[mk_small_numeral n,`n:num`] `word_add ms(word n):int64` in
  let sp=at 544 in
  let upper=INST[`word 1:byte`,`status:byte`] (SPEC_ALL CANDIDATE_CLIENT_INITIAL_TRANSCRIPT) in
  let rng=SPECL[`0x513ae8`;at 480;at 992;`ephemeral:int256`;at 1456;`word(0x384ee8+276):int64`;`state:int64`]
     CLIENT_GENERATE_SUCCESS in
  let uguard,ubody=dest_imp(concl upper) and _,rbody=dest_imp(concl rng) in
  let oh,ua=strip_comb ubody and _,ra=strip_comb rbody in
  let s,before=dest_abs(el 1 ra) in
  let retained=vsubst[sp,`sp:int64`]
   `aligned_bytes_loaded s (word 0x384ee8) candidate_client_initiate_mc /\
     client_initial_sha_domain (word_add sp(word 352)) obj s /\
     read X21 s=dst /\ read X25 s=word_add sp(word 448) /\
     read(memory :> bytes256(word_add state(word 344))) s=peer /\
     read(memory :> bytes256(word_add state(word 376))) s=binding /\
     read(memory :> bytes128(word 0x2013e0)) s=word 0x435f39313535325f4b4e5f6573696f4e /\
     read(memory :> bytes128(word 0x2018a0)) s=word 0x3635324148535f796c6f506168436168` in
  let frame=vsubst[el 3 ua,`f:armstate->armstate->bool`] `MAYCHANGE [SP;X29] ,, (f:armstate->armstate->bool)` in
  let guard=mk_conj(uguard,`nonoverlapping(ms:int64,1456)(word 0x513ae8,244)`) in
  let lengths=map fst [CANDIDATE_CLIENT_INITIATE_EXEC;CLIENT_ENTROPY_GENERATE_EXEC;CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;
     CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
  let rules=[client_initial_state_layout;client_initial_sha_domain;C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
    ALLPAIRS;ALL;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] @ lengths in
  let reduce=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
  let norm th=REWRITE_RULE rules(CONV_RULE reduce(REWRITE_RULE rules th)) in
  let call n th=let h=norm th in MP_TAC h THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE
       (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC);
      ARM_BIGSTEP_TAC CANDIDATE_CLIENT_INITIATE_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(oh,[hd ua;mk_abs(s,mk_conj(before,retained));el 2 ua;frame])),
    REWRITE_TAC rules THEN CONV_TAC reduce THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x384ee8) candidate_client_initiate_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SHA_STREAM_CODE_IMAGE;fst CANDIDATE_CLIENT_INITIATE_EXEC] THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    call "s1" rng THEN call "s2" upper THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
