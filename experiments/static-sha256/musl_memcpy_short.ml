(* Reuse the 188-byte prefix through 64, then simulate both straight-line
   medium branches for each possible length through 128. *)
let MUSL_CODE_PREFIX = prove
 (`SUB_LIST(0,188) snow_public_memcpy_mc=candidate_memcpy_mc`,
  REWRITE_TAC[snow_public_memcpy_mc;candidate_memcpy_mc] THEN CONV_TAC(LAND_CONV SUB_LIST_CONV) THEN REFL_TAC);;

let MUSL_COPY_SMALL =
 let run=SPEC_ALL CANDIDATE_MEMCPY_BOUNDED_COPY in let _,e=dest_imp(concl run) in
 let guard=`n<=64 /\ nonoverlapping(dst:int64,n)(word pc:int64,396)` in
 GEN_ALL(prove(mk_imp(guard,subst[`snow_public_memcpy_mc:byte list`,`candidate_memcpy_mc:byte list`]e),
 STRIP_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
 SUBGOAL_THEN `nonoverlapping (word pc:int64,188) (dst:int64,n)` ASSUME_TAC THENL[NONOVERLAPPING_TAC;ALL_TAC] THEN
 MP_TAC run THEN ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN ASM_REWRITE_TAC[] THEN
 DISCH_THEN MATCH_MP_TAC THEN MP_TAC(ISPECL[`s0:armstate`;`word pc:int64`;`snow_public_memcpy_mc:byte list`;`188`] aligned_bytes_loaded_sub_list_zero) THEN ASM_REWRITE_TAC[MUSL_CODE_PREFIX]));;

let musl_medium_case n =
  let width=8 and front=[0;8;16;24;32;40;48;56] in
  let offsets,steps,stores = if n<=96 then front@[n-32;n-24;n-16;n-8],23,6
    else front@[n-64;n-56;n-48;n-40;n-32;n-24;n-16;n-8],27,8 in
  let address = REWRITE_CONV [WORD_ADD_ASSOC_CONSTS;WORD_ADD_0] THENC
                NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0] in
  let read_chunk = match width with
    | 1 -> `read (memory :> bytes8 a) (s0:armstate)`
    | 4 -> `read (memory :> bytes32 a) (s0:armstate)`
    | _ -> `read (memory :> bytes64 a) (s0:armstate)` in
  let add_input offset (asl,w) =
    let addr = vsubst [mk_small_numeral offset,`i:num`] `word_add (src:int64) (word i)` in
    let tm = vsubst [rand(concl(address addr)),`a:int64`] read_chunk in
    let th = (PURE_REWRITE_CONV[READ_MEMORY_BYTESIZED_SPLIT] THENC address THENC
              PURE_REWRITE_CONV(map snd asl)) tm in
    ASSUME_TAC th (asl,w) in
  let bytes_of_store th =
    let l,_ = dest_eq(concl th) in
    let read,args = strip_comb l in
    if fst(dest_const read) <> "read" || type_of l = `:byte` ||
       not (vfree_in `dst:int64` (hd args)) then failwith "not a wide destination store";
    let th' = CONV_RULE (PURE_REWRITE_CONV [READ_MEMORY_BYTESIZED_UNSPLIT] THENC
                         DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV THENC address) th in
    CONJUNCTS th' in
  let split_stores (asl,w) =
    MAP_EVERY ASSUME_TAC (flat(mapfilter (bytes_of_store o snd) asl)) (asl,w) in
  let statement = vsubst [mk_small_numeral n,`n:num`]
   `!pc dst src lr octet.
       nonoverlapping (word pc,396) (dst,n)
       ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) snow_public_memcpy_mc /\ read PC s = word pc /\
              read X0 s = dst /\ read X1 s = src /\ read X2 s = word n /\ read X30 s = lr /\
              candidate_copy_view src n octet s)
         (\s. read PC s = lr /\ read X0 s = dst /\ candidate_copy_view dst n octet s)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])` in
  prove(statement,
    REPEAT STRIP_TAC THEN REWRITE_TAC (candidate_copy_view::MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI::
      MODIFIABLE_SIMD_REGS::MODIFIABLE_GPRS::MODIFIABLE_UPPER_SIMD_REGS::SOME_FLAGS::(!simulation_precanon_thms)) THEN
    CONV_TAC (DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
    ENSURES_INIT_TAC "s0" THEN MAP_EVERY add_input (setify offsets) THEN
    (if width = 1 then ALL_TAC else
       DISCARD_ASSUMPTIONS_TAC (fun th -> try
         let l = lhs(concl th) in type_of l = `:byte` && vfree_in `src:int64` l
         with Failure _ -> false)) THEN
    MAP_EVERY (fun i -> ARM_SINGLE_STEP_TAC MUSL_COPY_EXEC ("s"^string_of_int i) THEN
      (if i >= steps - stores && i < steps then split_stores else ALL_TAC)) (1--steps) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let medium_cases=map musl_medium_case (65--128);;
let medium_bytes=prove
 (`!j. j<64 ==> !pc dst src lr octet. nonoverlapping (word pc,396) (dst,65+j)
       ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) snow_public_memcpy_mc /\ read PC s = word pc /\
              read X0 s=dst /\ read X1 s=src /\ read X2 s=word(65+j) /\ read X30 s=lr /\
              candidate_copy_view src (65+j) octet s)
         (\s. read PC s=lr /\ read X0 s=dst /\ candidate_copy_view dst (65+j) octet s)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE[memory :> bytes(dst,65+j)])`,
   CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC medium_cases);;

let MUSL_COPY_MEDIUM = prove
 (`!n pc dst src lr data. 65<=n /\ n<=128 /\ nonoverlapping(dst,n)(word pc,396)
  ==> ensures arm (\s. aligned_bytes_loaded s (word pc) snow_public_memcpy_mc /\ read PC s=word pc /\
      read X0 s=dst /\ read X1 s=src /\ read X2 s=word n /\ read X30 s=lr /\ read(memory :> bytes(src,n))s=data)
     (\s. read PC s=lr /\ read X0 s=dst /\ read(memory :> bytes(dst,n))s=data)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE[memory :> bytes(dst,n)])`,
 REPEAT GEN_TAC THEN STRIP_TAC THEN
 SUBGOAL_THEN `n-65<64 /\ 65+(n-65)=n` STRIP_ASSUME_TAC THENL[ASM_ARITH_TAC;ALL_TAC] THEN
 SUBGOAL_THEN `nonoverlapping(word pc:int64,396)(dst:int64,n)` ASSUME_TAC THENL[NONOVERLAPPING_TAC;ALL_TAC] THEN
 REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
 MP_TAC(SPECL[`pc:num`;`dst:int64`;`src:int64`;`lr:int64`;`\i. read(memory :> bytes8(word_add src(word i)))(s0:armstate)`]
     (MATCH_MP(SPEC `n-65` medium_bytes)(ASSUME `n-65<64`))) THEN
 ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
 ANTS_TAC THENL[ASM_REWRITE_TAC[candidate_copy_view];ALL_TAC] THEN
 MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM]EVENTUALLY_MONO) THEN ASM_MESON_TAC[CANDIDATE_COPY_VIEW_VALUE]);;
