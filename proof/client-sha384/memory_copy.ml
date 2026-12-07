let CLIENT_MEMCPY_MEDIUM_VIEW =
  let cases=map (bounded_memcpy_path client_copy_mc CLIENT_COPY_EXEC 252) (65--128) in
  prove
   (`!n. n<129 ==> 65<=n ==> !pc dst src lr octet.
       nonoverlapping (word pc,252) (dst,n)
       ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) client_copy_mc /\ read PC s=word pc /\
              read X0 s=dst /\ read X1 s=src /\ read X2 s=word n /\ read X30 s=lr /\
              candidate_copy_view src n octet s)
         (\s. read PC s=lr /\ read X0 s=dst /\ candidate_copy_view dst n octet s)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])`,
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC cases);;

let CLIENT_MEMCPY_BOUNDED_COPY = prove
 (`!n pc dst src lr data.
    n<=128 /\ nonoverlapping (word pc,252) (dst,n) ==>
    ensures arm
    (\s. aligned_bytes_loaded s (word pc) client_copy_mc /\ read PC s=word pc /\
         read X0 s=dst /\ read X1 s=src /\ read X2 s=word n /\ read X30 s=lr /\
         read (memory :> bytes(src,n)) s=data)
    (\s. read PC s=lr /\ read X0 s=dst /\ read (memory :> bytes(dst,n)) s=data)
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `n<=64` THENL
   [MP_TAC(SPEC_ALL CANDIDATE_MEMCPY_BOUNDED_COPY) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    REWRITE_TAC[ensures] THEN DISCH_TAC THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[CLIENT_SHORT_COPY_LOADED];
    SUBGOAL_THEN `n<129 /\ 65<=n` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`pc:num`;`dst:int64`;`src:int64`;`lr:int64`;
                  `\i. read (memory :> bytes8(word_add src (word i))) s0`]
       (MATCH_MP (MATCH_MP (SPEC `n:num` CLIENT_MEMCPY_MEDIUM_VIEW) (ASSUME `n<129`)) (ASSUME `65<=n`))) THEN
    ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[candidate_copy_view];ALL_TAC] THEN
    MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
    ASM_MESON_TAC[CANDIDATE_COPY_VIEW_VALUE]]);;
