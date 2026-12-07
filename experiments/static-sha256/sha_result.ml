(* Entry-to-return frame and termination for the concrete 32-byte SHA result.
   sp is the 256-byte result frame and cs the 176-byte compression frame. *)
let SHA_RESULT_POSTCOMPRESS_LOADED =
  let def = find (fun th -> is_eq(concl th) && lhs(concl th) = `sha_result_postcompress:byte list`)
                 (!the_definitions) in
  prove(`!s pc. aligned_bytes_loaded s (word pc) sha_result_mc
              ==> aligned_bytes_loaded s (word(pc+172)) sha_result_postcompress`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[def; WORD_ADD] THEN
    MATCH_MP_TAC aligned_bytes_loaded_sub_list THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC DIVIDES_CONV);;

(* The compression safety/return proof accepts every data pointer. *)
let SHA_RESULT_COMPRESS_ONE =
  let compressed = SPECL [`pc:num`;`cs:int64`;`obj:int64`;`data:int64`;`1`;`lr:int64`]
                     CANDIDATE_COMPRESS_SUBROUTINE_FRAME in
  let guard,target = dest_imp(concl compressed) in
  let head,args = strip_comb target in
  let step,pre,post,frame = match args with [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let s,b = dest_abs pre in
  let simplified = rhs (concl(REWRITE_CONV[C_ARGUMENTS] b)) in
  let pre' = mk_abs(s,list_mk_conj(filter (fun t -> not(vfree_in `data:int64` t)) (conjuncts simplified))) in
  GEN_ALL(prove(mk_imp(guard,list_mk_comb(head,[step;pre';post;frame])),
    DISCH_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
    MP_TAC(INST [`read X1 s0`,`data:int64`] compressed) THEN
    ASM_REWRITE_TAC[ensures;C_ARGUMENTS] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
    ASM_REWRITE_TAC[]));;

let SHA_RESULT_SUBROUTINE_RESTORES =
  let abi = [C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_GPRS;
             MODIFIABLE_SIMD_REGS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let ready =
   `aligned_bytes_loaded s (word(pc+20524)) candidate_compress_mc /\
    aligned_bytes_loaded s (word(pc+306016)) candidate_memset_mc /\
    read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
    read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
    read SP s = sp /\ read X29 s = word_add sp (word 192) /\ read X19 s = out /\
    read X20 s = word 32 /\ read X21 s = obj /\
    read (memory :> bytes64(word_add sp (word 192))) s = fp /\
    read (memory :> bytes64(word_add sp (word 200))) s = lr /\
    read (memory :> bytes64(word_add sp (word 208))) s = r23 /\
    read (memory :> bytes64(word_add sp (word 224))) s = r22 /\
    read (memory :> bytes64(word_add sp (word 232))) s = r21 /\
    read (memory :> bytes64(word_add sp (word 240))) s = r20 /\
    read (memory :> bytes64(word_add sp (word 248))) s = r19` in
  let mid extra = rhs(concl(REWRITE_CONV[C_ARGUMENTS] (mk_abs(`s:armstate`,mk_conj(ready,extra))))) in
  let use th =
    MP_TAC(REWRITE_RULE abi th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC (map (fun x -> CONJ (fst x) TRUTH)
      [SHA_RESULT_EXEC; CANDIDATE_COMPRESS_EXEC; CANDIDATE_MEMSET_EXEC]) "s0" "s1" THEN
    ASM_SIMP_TAC[C_ARGUMENTS;SHA_RESULT_POSTCOMPRESS_LOADED] in
  let go th = MP_TAC th THEN ANTS_TAC THENL
    [REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC ORELSE ASM_ARITH_TAC);
     DISCH_THEN use] in
  let cut n extra first =
    ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n)) (mid extra) THEN
    CONJ_TAC THENL [first;ALL_TAC] in
  let compress ret =
    let th = INST [`pc+20524`,`pc:num`;ret,`lr:int64`] (SPEC_ALL SHA_RESULT_COMPRESS_ONE) in
    go th in
  let first_call = cut 20524
    `read X23 s = word_add sp (word 128) /\ C_ARGUMENTS [obj;word_add obj (word 40);word 1] s /\
      read X30 s = word(pc+128)` (use(SPEC_ALL SHA_RESULT_FIRST_COMPRESS_CALL)) THEN
    cut 128 `read X23 s = word_add sp (word 128)` (compress `word(pc+128):int64`) THEN
    go(SPEC_ALL SHA_RESULT_SECOND_BLOCK) in
  let dispatch = go(SPEC_ALL SHA_RESULT_PAD_START) in
  prove
   (`!pc sp cs obj out p lr fp r23 r22 r21 r20 r19.
    pc = 0xb42850 /\ aligned 16 sp /\ aligned 16 cs /\ word_add cs (word 176) = sp /\
    p < 64 /\ val obj + 105 < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(sp,256);(cs,176);(obj,105);(out,32)]
      [(word pc,492);(word(pc+20524),7880);(word(pc+306016),128);
       (word 0x202d18,16);(word 0x202d28,16)] /\
    ALLPAIRS nonoverlapping [(sp,256)] [(out,32);(obj,105);(cs,176)] /\
    nonoverlapping (obj,105) (cs,176) /\ nonoverlapping (obj,105) (out,32)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word pc /\
         aligned_bytes_loaded s (word(pc+20524)) candidate_compress_mc /\
         aligned_bytes_loaded s (word(pc+306016)) candidate_memset_mc /\
         read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
         read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
         read SP s = word_add sp (word 256) /\ C_ARGUMENTS [obj;out;word 32] s /\
         read (memory :> bytes8(word_add obj (word 104))) s = word p /\
         read X30 s = lr /\ read X29 s = fp /\ read X23 s = r23 /\ read X22 s = r22 /\
         read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19)
    (\s. read PC s = lr /\ read SP s = word_add sp (word 256) /\ read X30 s = lr /\
         read X29 s = fp /\ read X23 s = r23 /\ read X22 s = r22 /\ read X21 s = r21 /\
         read X20 s = r20 /\ read X19 s = r19 /\
         read (memory :> bytes8(word_add obj (word 104))) s = word 0)
    (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(out,32);
                memory :> bytes(sp,256);memory :> bytes(cs,176)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN REWRITE_TAC abi THEN
    cut 160 `T`
     (ASM_CASES_TAC `p=63` THENL
       [cut 108 `T` dispatch THEN first_call;
        SUBGOAL_THEN `p < 63` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
        cut 80 `read X8 s = word_add obj (word(40+p)) /\ read X23 s = word p` dispatch THEN
        cut 306016 `C_ARGUMENTS [word_add obj (word(41+p));word 0;word(63-p)] s /\
                    read X30 s = word(pc+96) /\ read X23 s = word p`
          (go(SPEC_ALL SHA_RESULT_MEMSET_CALL)) THEN
        cut 96 `read X23 s = word p`
          (go(SPECL [`63-p`;`pc+306016`;`word_add obj (word(41+p)):int64`;`word 0:int64`;
                     `word(pc+96):int64`] CANDIDATE_MEMSET_BOUNDED_FRAME)) THEN
        ASM_CASES_TAC `p < 56` THENL
         [cut 152 `T` (go(SPEC_ALL SHA_RESULT_PADDING_BRANCH)) THEN go(SPEC_ALL SHA_RESULT_ONE_BLOCK);
          cut 108 `T` (go(SPEC_ALL SHA_RESULT_PADDING_BRANCH)) THEN first_call]]) THEN
    cut 20524 `read X0 s = obj /\ read X2 s = word 1 /\ read X30 s = word(pc+172)`
      (use(SPEC_ALL SHA_RESULT_FINAL_COMPRESS_ANY)) THEN
    cut 172 `T` (compress `word(pc+172):int64`) THEN
    go(INST [`pc+172`,`pc:num`] (SPEC_ALL SHA_RESULT_POSTCOMPRESS_RETURNS)));;

(* Remove the restored registers from the frame, then specialize the incoming
   cursor to the actual byte in the SHA object. *)
let SHA_RESULT_SUBROUTINE =
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let saved = ["fp",`X29`;"r23",`X23`;"r22",`X22`;"r21",`X21`;
               "r20",`X20`;"r19",`X19`] in
  let forget_saved pred =
    let s,b = dest_abs pred in
    let reads = map (fun (_,r) -> list_mk_icomb "read" [r;s]) saved in
    mk_abs(s,list_mk_conj (filter (fun t -> not(is_eq t && mem(lhs t) reads)) (conjuncts b))) in
  let broad = SPEC_ALL SHA_RESULT_SUBROUTINE_RESTORES in
  let guard,old = dest_imp(concl broad) in
  let head,args = strip_comb old in
  let step,pre,post,frame = match args with [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let narrow = `MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(out,32);
                memory :> bytes(sp,256);memory :> bytes(cs,176)]` in
  let pre',post' = forget_saved pre,forget_saved post in
  let saved_th = prove(mk_imp(guard,list_mk_comb(head,[step;pre';post';narrow])),
    DISCH_TAC THEN REWRITE_TAC abi THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun (name,r) -> ENSURES_PRESERVED_TAC name r) saved THEN
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC [pre;post] THEN
    BETA_TAC THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN
    CONJ_TAC THENL [REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC; ACCEPT_TAC(MP broad (ASSUME guard))]) in
  let p = `p:num` in
  let layout = list_mk_conj(filter (fun t -> not(vfree_in p t)) (conjuncts guard)) in
  let s,b = dest_abs pre' in
  let with_cursor = mk_abs(s,list_mk_conj(map (fun t -> if vfree_in p t then
      `val(read (memory :> bytes8(word_add obj (word 104))) s) < 64` else t) (conjuncts b))) in
  let body = mk_imp(layout,list_mk_comb(head,[step;with_cursor;post';narrow])) in
  let vars = fst(strip_forall(concl SHA_RESULT_SUBROUTINE_RESTORES)) in
  GENL (filter (fun v -> vfree_in v body) vars) (prove(body,
    STRIP_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN STRIP_TAC THEN
    MP_TAC(INST [`val(read (memory :> bytes8(word_add obj (word 104))) s0)`,p] saved_th) THEN
    ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
    ASM_REWRITE_TAC[WORD_VAL] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM(ASSUME `pc = 0xb42850`)] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;
