(* For a bounded copy the linked routine first reads all of its source
   chunks, then writes the destination. The short paths use overlapping
   head and tail chunks, so preserve their individual byte equations. *)
let candidate_copy_view = new_definition
 `candidate_copy_view p n (octet:num->byte) s <=>
    !i. i < n ==> read (memory :> bytes8(word_add p (word i))) s = octet i`;;

let bounded_memcpy_path code exec size n =
  let width,offsets,steps =
    if n = 0 then 1,[],12
    else if n < 4 then 1,[0;n/2;n-1],19
    else if n < 8 then 4,[0;n-4],15
    else if n < 16 then 8,[0;n-8],14
    else if n <= 32 then 8,[0;8;n-16;n-8],13
    else if n <= 64 then 8,[0;8;16;24;n-32;n-24;n-16;n-8],17
    else if n <= 128 then
      let head = [0;8;16;24;32;40;48;56] in
      let tail = if n<=96 then [32;24;16;8] else [64;56;48;40;32;24;16;8] in
      8,head @ map (fun off -> n-off) tail,(if n<=96 then 23 else 27)
    else failwith "This memcpy proof covers at most 128 bytes" in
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
  (* The medium paths write two 64-bit words per STP. Previously projected
     words already have individual byte equations in the context. *)
  let stores = if n<=64 then [] else
    (if n<=96 then [] else [n-64;n-48]) @ [0;16;32;48;n-32;n-16] in
  let destinations i =
    if n<=64 || i<steps-length stores || i>=steps then [] else
    let off=el (i-(steps-length stores)) stores in
    map (fun k->rand(concl(address(vsubst[mk_small_numeral k,`i:num`]
                  `memory :> bytes64(word_add (dst:int64) (word i))`)))) [off;off+8] in
  let bytes_of_store selected th =
    let l,_ = dest_eq(concl th) in
    let read,args = strip_comb l in
    if fst(dest_const read) <> "read" || type_of l = `:byte` ||
       not (vfree_in `dst:int64` (hd args)) || (selected<>[] && not(mem (hd args) selected))
       then failwith "not a selected wide destination store";
    let th' = CONV_RULE (PURE_REWRITE_CONV [READ_MEMORY_BYTESIZED_UNSPLIT] THENC
                         DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV THENC address) th in
    CONJUNCTS th' in
  let split_stores i (asl,w) =
    let selected=destinations i in
    MAP_EVERY ASSUME_TAC (flat(mapfilter (bytes_of_store selected o snd) asl)) (asl,w) in
  let statement = vsubst [lhs(concl code),`copy_code:byte list`;mk_small_numeral size,`size:num`;
                          mk_small_numeral n,`n:num`]
   `!pc dst src lr octet.
       nonoverlapping (word pc,size) (dst,n)
       ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) copy_code /\ read PC s = word pc /\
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
    MAP_EVERY (fun i -> ARM_SINGLE_STEP_TAC exec ("s"^string_of_int i) THEN
      (if i >= steps - (if n<=64 then 4 else length stores) && i < steps then split_stores i else ALL_TAC)) (1--steps) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let candidate_copy_path = bounded_memcpy_path candidate_memcpy_mc CANDIDATE_MEMCPY_EXEC 188;;

let CANDIDATE_COPY_VIEW_VALUE = prove
 (`!dst src n s t.
     candidate_copy_view dst n (\i. read (memory :> bytes8(word_add src (word i))) s) t
     ==> read (memory :> bytes(dst,n)) t = read (memory :> bytes(src,n)) s`,
  REWRITE_TAC[candidate_copy_view;READ_COMPONENT_COMPOSE;BYTES8_ELEMENT;READ_ELEMENT;READ_BYTES] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let CANDIDATE_MEMCPY_BOUNDED_COPY =
  let cases = map candidate_copy_path (0--64) in
  let bytelib = prove
   (`!n. n < 65 ==> !pc dst src lr octet.
       nonoverlapping (word pc,188) (dst,n)
       ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) candidate_memcpy_mc /\ read PC s = word pc /\
              read X0 s = dst /\ read X1 s = src /\ read X2 s = word n /\ read X30 s = lr /\
              candidate_copy_view src n octet s)
         (\s. read PC s = lr /\ read X0 s = dst /\ candidate_copy_view dst n octet s)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])`,
    CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC cases) in
  prove
   (`!n pc dst src lr data.
       n <= 64 /\ nonoverlapping (word pc,188) (dst,n)
       ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) candidate_memcpy_mc /\ read PC s = word pc /\
              read X0 s = dst /\ read X1 s = src /\ read X2 s = word n /\ read X30 s = lr /\
              read (memory :> bytes(src,n)) s = data)
         (\s. read PC s = lr /\ read X0 s = dst /\ read (memory :> bytes(dst,n)) s = data)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(dst,n)])`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `n < 65` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ensures] THEN
    X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
    MP_TAC (SPECL [`pc:num`;`dst:int64`;`src:int64`;`lr:int64`;
      `\i. read (memory :> bytes8(word_add src (word i))) s0`]
      (MATCH_MP (SPEC `n:num` bytelib) (ASSUME `n < 65`))) THEN
    ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[candidate_copy_view]; ALL_TAC] THEN
    MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
    ASM_MESON_TAC[CANDIDATE_COPY_VIEW_VALUE]);;
