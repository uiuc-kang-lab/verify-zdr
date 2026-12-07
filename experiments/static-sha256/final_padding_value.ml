(* The SHA object counts compressed blocks and keeps a separate byte cursor.
   The native REV turns the length into big-endian bytes when stored. *)
let SHA256_PAD_LENGTH_BITS = prove
 (`!blocks p. p < 64 ==>
     word_or (word_shl (word blocks:int64) 9) (word_shl (word p) 3) =
     word(8 * (64 * blocks + p))`,
  let packed = BITBLAST_RULE
    `!x y:int64. word_or (word_shl x 9) (word_shl (word_and y (word 63)) 3) =
                 word_add (word_shl x 9) (word_shl (word_and y (word 63)) 3)` in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word blocks:int64`;`word p:int64`] packed) THEN
  SUBGOAL_THEN `word_and (word p:int64) (word 63) = word p` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `63 = 2 EXP 6 - 1`;WORD_AND_MASK_WORD;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[ARITH;MOD_LT;ARITH_RULE `p < 64 ==> p < 18446744073709551616`];
    REWRITE_TAC[WORD_SHL_WORD;GSYM WORD_ADD;ARITH] THEN
    REWRITE_TAC[ARITH_RULE `512*b + 8*p = 8*(64*b+p)`]]);;

let SHA_RESULT_PAD_MARKER_LENGTH = prove
 (`!pc sp obj out p blocks fp lr r23 r22 r21 r20 r19.
    aligned 16 sp /\ p < 64 /\ val obj + 105 < 2 EXP 64 /\
    nonoverlapping (sp,256) (word pc,492) /\ nonoverlapping (sp,256) (obj,105) /\
    nonoverlapping (obj,105) (word pc,492)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word pc /\
          read SP s = word_add sp (word 256) /\ C_ARGUMENTS [obj;out;word 32] s /\
          read X29 s = fp /\ read X30 s = lr /\ read X23 s = r23 /\ read X22 s = r22 /\
          read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
          read (memory :> bytes8(word_add obj (word 104))) s = word p /\
          read (memory :> bytes64(word_add obj (word 32))) s = word blocks)
     (\s. read PC s = (if p = 63 then word(pc+108) else word(pc+80)) /\ read SP s = sp /\
          read X29 s = word_add sp (word 192) /\ read X21 s = obj /\ read X23 s = word p /\
          read X8 s = word_add obj (word(40+p)) /\ read X19 s = out /\ read X20 s = word 32 /\
          read (memory :> bytes64(word_add sp (word 192))) s = fp /\
          read (memory :> bytes64(word_add sp (word 200))) s = lr /\
          read (memory :> bytes64(word_add sp (word 208))) s = r23 /\
          read (memory :> bytes64(word_add sp (word 224))) s = r22 /\
          read (memory :> bytes64(word_add sp (word 232))) s = r21 /\
          read (memory :> bytes64(word_add sp (word 240))) s = r20 /\
          read (memory :> bytes64(word_add sp (word 248))) s = r19 /\
          read X22 s = word_bytereverse (word(8 * (64 * blocks + p))) /\
          read (memory :> bytes8(word_add obj (word(40+p)))) s = word 128)
     (MAYCHANGE [PC;SP;X8;X9;X10;X19;X20;X21;X22;X23;X29] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(sp,256);memory :> bytes(word_add obj (word(40+p)),1)] ,,
      MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(word_zx(word_zx(word p:byte):int32):int64) = word p` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ZX_WORD;DIMINDEX_8;DIMINDEX_32;ARITH] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `p < 64 ==> p < 256 /\ p < 4294967296`]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word p:int32) = p /\ val(word p:int64) = p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32;DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_SIM_TAC SHA_RESULT_EXEC (1--20) THEN
  ASM_REWRITE_TAC[WORD_ZX_WORD;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;DIMINDEX_32;DIMINDEX_8] THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `p < 64 ==> p < 18446744073709551616`;SHA256_PAD_LENGTH_BITS]);;

let SHA256_READ_BYTES_JOIN = prove
 (`!a m n s. read (memory :> bytes(a,m+n)) s = read (memory :> bytes(a,m)) s +
      2 EXP (8*m) * read (memory :> bytes(word_add a (word m),n)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE]);;

let SHA256_ALL_ZERO_BYTES = prove
 (`!dst n s. (!i. i < n ==> read (memory :> bytes8(word_add dst (word i))) s = word 0)
           ==> read (memory :> bytes(dst,n)) s = 0`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL];
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ARITH_RULE `SUC n = n+1`;SHA256_READ_BYTES_JOIN;READ_MEMORY_BYTES_BYTES8] THEN
    ASM_SIMP_TAC[VAL_WORD_0;LT;LT_SUC;MULT_CLAUSES;ADD_CLAUSES] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LT]]);;

let sha256_zero_halves =
  map BITBLAST_RULE
   [`(word_join (h:int64) (l:int64):int128 = word 0) <=> h = word 0 /\ l = word 0`;
    `(word_join (h:int32) (l:int32):int64 = word 0) <=> h = word 0 /\ l = word 0`;
    `(word_join (h:int16) (l:int16):int32 = word 0) <=> h = word 0 /\ l = word 0`;
    `(word_join (h:byte) (l:byte):int16 = word 0) <=> h = word 0 /\ l = word 0`];;

let sha256_zero_memset_case n =
  let steps = if n=0 then 11 else if n=1 then 13 else if n<4 then 14
    else if n<8 then 12 else if n<32 then 11 else if n<64 then 13 else 12 in
  let project th =
    let l,r = dest_eq(concl th) in
    if not (mem (type_of r) [`:int128`;`:int64`;`:int32`;`:int16`]) ||
       not (can (find_term (fun t -> t = `memory`)) l) then failwith "store";
    let eq = CONV_RULE (RAND_CONV WORD_REDUCE_CONV) th in
    if fst(dest_const(rator(rand(concl eq)))) <> "word" || rand(rand(concl eq)) <> `0` then failwith "nonzero";
    CONJUNCTS(CONV_RULE (DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
       (REWRITE_RULE(READ_MEMORY_BYTESIZED_SPLIT::sha256_zero_halves) eq)) in
  let step i = ARM_SINGLE_STEP_TAC CANDIDATE_MEMSET_EXEC ("s"^string_of_int i) THEN
    (fun (asl,g) -> MAP_EVERY ASSUME_TAC
      (flat (mapfilter (project o snd) asl)) (asl,g)) in
  prove(vsubst [mk_small_numeral n,`n:num`]
    `!pc dst lr. nonoverlapping (word pc,128) (dst,n)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_memset_mc /\ read PC s = word pc /\
           C_ARGUMENTS [dst;word 0;word n] s /\ read X30 s = lr)
       (\s. read PC s = lr /\ read X0 s = dst /\ read (memory :> bytes(dst,n)) s = 0)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])`,
    REPEAT STRIP_TAC THEN REWRITE_TAC(C_ARGUMENTS::candidate_compress_abi @ !simulation_precanon_thms) THEN
    ENSURES_INIT_TAC "s0" THEN MAP_EVERY step (1--steps) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SHA256_ALL_ZERO_BYTES THEN
    CONV_TAC EXPAND_CASES_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0]);;


(* Project each linked store into its zero bytes before another overlapping
   store can obscure the earlier wide read. Dispatch over the finite domain. *)
let CANDIDATE_MEMSET_BOUNDED_ZERO =
  let cases = map sha256_zero_memset_case (0--64) in
  let statement =
    `!n pc dst lr. n <= 64 /\ nonoverlapping (word pc,128) (dst,n)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_memset_mc /\ read PC s = word pc /\
            C_ARGUMENTS [dst;word 0;word n] s /\ read X30 s = lr)
       (\s. read PC s = lr /\ read X0 s = dst /\ read (memory :> bytes(dst,n)) s = 0)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])` in
  let split = ARITH_RULE `n <= k + 1 ==> n = k + 1 \/ n <= k` in
  let rec dispatch = function
    | [zero] -> SUBGOAL_THEN `n = 0` SUBST_ALL_TAC THENL
                 [ASM_ARITH_TAC; MATCH_MP_TAC zero THEN FIRST_ASSUM ACCEPT_TAC]
    | th::remaining ->
      let k = mk_small_numeral (length remaining - 1) in
      let step = CONV_RULE NUM_REDUCE_CONV (INST [k,`k:num`] split) in
      FIRST_ASSUM (DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o MATCH_MP step) THENL
        [MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC; dispatch remaining]
    | [] -> failwith "missing bounded libc case" in
  prove(statement, REPEAT GEN_TAC THEN STRIP_TAC THEN dispatch (rev cases));;

(* Read the final eight bytes as the little-endian number underlying X22. *)
let SHA256_READ_NUM_8 = prove
 (`!a s. read (memory :> bytes(a,8)) s = val(read (memory :> bytes64 a) s)`,
  REWRITE_TAC[BYTES64_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_64;ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;
let SHA256_READ_NUM_16 = prove
 (`!a s. read (memory :> bytes(a,16)) s = val(read (memory :> bytes128 a) s)`,
  REWRITE_TAC[BYTES128_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_128;ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;

let SHA_RESULT_ONE_BLOCK_VALUE = prove
 (`!pc obj prefix len.
    nonoverlapping (obj,105) (word pc,492) /\ val obj + 105 < 2 EXP 64
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word(pc+152) /\
          read X21 s = obj /\ read X22 s = len /\
          read (memory :> bytes(word_add obj (word 40),56)) s = prefix)
     (\s. read PC s = word(pc+20524) /\ read X30 s = word(pc+172) /\
          C_ARGUMENTS [obj;word_add obj (word 40);word 1] s /\
          read (memory :> bytes(word_add obj (word 40),64)) s = prefix + 2 EXP 448 * val len)
     (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [memory :> bytes(word_add obj (word 96),8)] ,,
      MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `64 = 56+8`] THEN REWRITE_TAC[SHA256_READ_BYTES_JOIN;SHA256_READ_NUM_8] THEN
  ARM_SIM_TAC SHA_RESULT_EXEC (1--5) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH]);;

let SHA_RESULT_SECOND_BLOCK_VALUE = prove
 (`!pc sp obj len. aligned 16 sp /\ nonoverlapping (sp,256) (word pc,492)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word(pc+128) /\
          read X23 s = word_add sp (word 128) /\ read X29 s = word_add sp (word 192) /\
          read X21 s = obj /\ read X22 s = len)
     (\s. read PC s = word(pc+20524) /\ read X30 s = word(pc+172) /\
          C_ARGUMENTS [obj;word_add sp (word 128);word 1] s /\
          read (memory :> bytes(word_add sp (word 128),64)) s = 2 EXP 448 * val len)
     (MAYCHANGE [PC;X0;X1;X2;X30] ,, MAYCHANGE [Q0] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 128),64)] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `64 = 16+(16+(16+(8+8)))`] THEN
  REWRITE_TAC[SHA256_READ_BYTES_JOIN;SHA256_READ_NUM_8;SHA256_READ_NUM_16;
              GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  ARM_SIM_TAC SHA_RESULT_EXEC (1--9) THEN
  ASM_REWRITE_TAC[VAL_WORD_0;MULT_CLAUSES;ADD_CLAUSES;MULT_ASSOC;ARITH] THEN
  CONV_TAC WORD_RULE);;

let SHA256_ZERO_BYTES_PREFIX = prove
 (`!s a n m. m <= n /\ read (memory :> bytes(a,n)) s = 0
             ==> read (memory :> bytes(a,m)) s = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`;`n:num`;`m:num`;`read memory s`] READ_BYTES_MOD) THEN
  ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN n m = m`;MOD_0]);;

let SHA256_MARKED_ZERO_BYTES = prove
 (`!s obj p n prefix. p < n /\ n <= 64 /\
      read (memory :> bytes(word_add obj (word 40),p)) s = prefix /\
      read (memory :> bytes8(word_add obj (word(40+p)))) s = word 128 /\
      read (memory :> bytes(word_add obj (word(41+p)),63-p)) s = 0
      ==> read (memory :> bytes(word_add obj (word 40),n)) s = prefix + 128 * 2 EXP (8*p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add obj (word(41+p)),n-(p+1))) s = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s:armstate`;`word_add obj (word(41+p)):int64`;`63-p`;`n-(p+1)`]
                         SHA256_ZERO_BYTES_PREFIX) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
    [ARITH_RULE `p < n ==> n = p + (1 + (n-(p+1)))` |> C MATCH_MP (ASSUME `p < n`)] THEN
  ASM_REWRITE_TAC[SHA256_READ_BYTES_JOIN;READ_MEMORY_BYTES_BYTES8;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
    ARITH_RULE `(40+p)+1 = 41+p /\ 40+(p+1) = 41+p`;MULT_CLAUSES;ADD_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC);;

let SHA_RESULT_PAD_BUFFER =
  let stable =
   `aligned_bytes_loaded s (word(pc+306016)) candidate_memset_mc /\
     read SP s = sp /\ read X29 s = word_add sp (word 192) /\
     read X19 s = out /\ read X20 s = word 32 /\ read X21 s = obj /\ read X23 s = word p /\
     read X22 s = word_bytereverse(word(8*(64*blocks+p))) /\
     read (memory :> bytes(word_add obj (word 40),p)) s = prefix /\
     read (memory :> bytes8(word_add obj (word(40+p)))) s = word 128 /\
     read (memory :> bytes64(word_add sp (word 192))) s = fp /\
     read (memory :> bytes64(word_add sp (word 200))) s = lr /\
     read (memory :> bytes64(word_add sp (word 208))) s = r23 /\
     read (memory :> bytes64(word_add sp (word 224))) s = r22 /\
     read (memory :> bytes64(word_add sp (word 232))) s = r21 /\
     read (memory :> bytes64(word_add sp (word 240))) s = r20 /\
     read (memory :> bytes64(word_add sp (word 248))) s = r19` in
  let zero = `read (memory :> bytes(word_add obj (word(41+p)),63-p)) s = 0` in
  let cut n extra tac =
    ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n))
      (mk_abs(`s:armstate`,mk_conj(stable,extra))) THEN CONJ_TAC THENL [tac;ALL_TAC] in
  let go th = MP_TAC th THEN (TRY(ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
     (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC ORELSE ASM_ARITH_TAC);ALL_TAC])) THEN
    REWRITE_TAC(C_ARGUMENTS::candidate_compress_abi) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC (map (fun rule -> CONJ (fst rule) TRUTH)
      [SHA_RESULT_EXEC;CANDIDATE_MEMSET_EXEC]) "s0" "s1" THEN ASM_REWRITE_TAC[] in
  let final_words sname = MP_TAC(SPECL [mk_var(sname,`:armstate`);`obj:int64`;`p:num`;
         `if p < 56 then 56 else 64`;`prefix:num`] SHA256_MARKED_ZERO_BYTES) THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC in
  let statement =
   `!pc sp obj out p blocks prefix fp lr r23 r22 r21 r20 r19.
    aligned 16 sp /\ p < 64 /\ val obj + 105 < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(sp,256);(obj,105)]
        [(word pc,492);(word(pc+306016),128)] /\ nonoverlapping (sp,256) (obj,105)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word pc /\
          aligned_bytes_loaded s (word(pc+306016)) candidate_memset_mc /\
          read SP s = word_add sp (word 256) /\ C_ARGUMENTS [obj;out;word 32] s /\
          read (memory :> bytes8(word_add obj (word 104))) s = word p /\
          read (memory :> bytes64(word_add obj (word 32))) s = word blocks /\
          read (memory :> bytes(word_add obj (word 40),p)) s = prefix /\
          read X29 s = fp /\ read X30 s = lr /\ read X23 s = r23 /\ read X22 s = r22 /\
          read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19)
     (\s. read PC s = (if p < 56 then word(pc+152) else word(pc+108)) /\ invariant s /\
          read (memory :> bytes(word_add obj (word 40),if p<56 then 56 else 64)) s =
            prefix + 128 * 2 EXP (8*p))
     (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(sp,256);memory :> bytes(word_add obj (word(40+p)),64-p)])` in
  let vars,body = strip_forall statement in
  prove(list_mk_forall(vars,vsubst [mk_abs(`s:armstate`,stable),`invariant:armstate->bool`] body),
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
    REWRITE_TAC(C_ARGUMENTS::candidate_compress_abi) THEN
    ASM_CASES_TAC `p = 63` THENL
     [go (SPEC_ALL SHA_RESULT_PAD_MARKER_LENGTH) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `p = 63`;ARITH]) THEN
      CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN
      MP_TAC(SPECL [`s1:armstate`;`obj:int64`;`63`;`64`;`prefix:num`] SHA256_MARKED_ZERO_BYTES) THEN
      ASM_REWRITE_TAC[ARITH;READ_MEMORY_BYTES_TRIVIAL] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      SUBGOAL_THEN `p < 63` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      cut 80 `read X8 s = word_add obj (word(40+p))` (go(SPEC_ALL SHA_RESULT_PAD_MARKER_LENGTH)) THEN
      cut 306016 `C_ARGUMENTS [word_add obj (word(41+p));word 0;word(63-p)] s /\ read X30 s = word(pc+96)`
        (go(SPEC_ALL SHA_RESULT_MEMSET_CALL)) THEN
      cut 96 zero (go(SPECL [`63-p`;`pc+306016`;`word_add obj (word(41+p)):int64`;
                             `word(pc+96):int64`] CANDIDATE_MEMSET_BOUNDED_ZERO)) THEN
      go(SPEC_ALL SHA_RESULT_PADDING_BRANCH) THEN final_words "s1"]);;
