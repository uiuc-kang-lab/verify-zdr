(* Connect the ten double rounds to the real in-place/disjoint-buffer XOR and
   counter update for a descriptor containing exactly one 64-byte block. *)
let CANDIDATE_CHACHA20_BULK_LOOP =
  let apply th =
    MP_TAC(REWRITE_RULE[SOME_FLAGS] th) THEN MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC;REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]] in
  prove(vsubst [chacha20_bulk_round_frame,`frame:armstate->armstate->bool`]
  `!pc v. ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+140) /\
        read X21 s = word 10 /\ chacha20_bulk_regs v s)
   (\s. read PC s = word(pc+532) /\ chacha20_bulk_regs (chacha20_rounds 10 v) s) frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP_TAC `10` `pc+140` `pc+528`
   `\i s. chacha20_bulk_regs (chacha20_rounds i v) s /\ read X21 s = word(10-i) /\
           (i = 0 \/ (read ZF s <=> i = 10))` THEN
  REWRITE_TAC[ARITH;SUB_0;CONJUNCT1 chacha20_rounds] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `word_sub (word(10-i)) (word 1):int64 = word(10-(i+1)) /\
                 (val(word(10-i):int64) = 1 <=> i+1 = 10)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `10-i = 1+(10-(i+1))` (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
         [ASM_ARITH_TAC;CONV_TAC WORD_RULE];
        ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `10-i < 2 EXP 64`] THEN ASM_ARITH_TAC];ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc+336`
      `\s. chacha20_bulk_column_regs (chacha20_columns (chacha20_rounds i v)) s /\
           read X21 s = word(10-(i+1)) /\ (read ZF s <=> i+1=10)` THEN CONJ_TAC THENL
     [apply (SPECL [`pc:num`;`chacha20_rounds i v`;`word(10-i):int64`] CANDIDATE_CHACHA20_BULK_COLUMNS);
      REWRITE_TAC[GSYM ADD1;CONJUNCT2 chacha20_rounds] THEN
      apply (SPECL [`pc:num`;`chacha20_columns (chacha20_rounds i v)`;`word(10-SUC i):int64`;`SUC i=10`]
        CANDIDATE_CHACHA20_BULK_DIAGONALS)];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(i=0) /\ ~(i=10)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[CHACHA20_BULK_REG_FIELDS] THEN ARM_SIM_TAC CANDIDATE_CHACHA_BULK_ROUNDS_EXEC [1];
    REWRITE_TAC[ARITH;CHACHA20_BULK_REG_FIELDS] THEN ARM_SIM_TAC CANDIDATE_CHACHA_BULK_ROUNDS_EXEC [1]]);;

(* The four scalar/vector transfers are the only instruction contracts.
   All other instructions in a whole one-block invocation run under arm. *)
let chacha20_bulk_fmov_contract = new_definition
 `chacha20_bulk_fmov_contract pc <=> !at gpr simd value.
     ((at = 548 /\ gpr = X1 /\ simd = Q0) \/ (at = 560 /\ gpr = X14 /\ simd = Q1) \/
      (at = 572 /\ gpr = X14 /\ simd = Q2) \/ (at = 608 /\ gpr = X12 /\ simd = Q3))
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+at) /\ read gpr s = value)
       (\s. read PC s = word(pc+(at+4)) /\ read simd s = (word_zx(word_zx value:int32):int128))
       (MAYCHANGE [PC] ,, MAYCHANGE [simd] ,, MAYCHANGE [events])`;;

let CANDIDATE_CHACHA_BULK_JOIN_EXEC =
  let size = fst CANDIDATE_CHACHA_BULK_OUTPUT_EXEC in
  let decoded = Array.copy(snd CANDIDATE_CHACHA_BULK_OUTPUT_EXEC) in
  let add (off,len) =
    let offset = mk_small_numeral off in
    let _,segment,exec = mk_sublist_of_mc ("candidate_chacha_bulk_join_" ^ string_of_int off ^ "_mc")
      candidate_chacha_apply_mc (offset,mk_small_numeral len) size in
    let loaded = UNDISCH(SPEC_ALL(ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_chacha_apply_mc segment off)) in
    let pc = mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),offset) in
    Array.iteri (fun i -> function None -> () | Some th ->
      let code = MATCH_MP (SPECL [`s:armstate`;pc] th) loaded in
      decoded.(i+off) <- Some(GENL [`s:armstate`;`pc:num`] (CONV_RULE (TOP_DEPTH_CONV NUM_RED_CONV)
        (REWRITE_RULE[GSYM ADD_ASSOC] (DISCH_ALL code))))) (snd exec) in
  List.iter add [532,16;552,8;564,8;576,32];
  size,decoded;;

let CHACHA20_BULK_READY_FIELDS =
  let rec expand tm =
    if fst(dest_type(type_of tm)) = "prod" then
      let th = SYM(ISPEC tm PAIR) in
      let x,y = dest_pair(rand(concl th)) in
      TRANS th (MK_COMB(AP_TERM (rator(rator(rand(concl th)))) (expand x),expand y))
    else REFL tm in
  let ty = fst(dest_fun_ty(type_of `chacha20_bulk_regs`)) in
  CONV_RULE (RAND_CONV (PURE_REWRITE_CONV[chacha20_bulk_feedforward_ready]))
    (AP_THM (MK_COMB (AP_TERM `chacha20_bulk_feedforward_ready sp` (expand (mk_var("v",ty))),
                      expand (mk_var("w",ty)))) `s:armstate`);;

let CANDIDATE_CHACHA20_BULK_BLOCK_WITH_FMOV =
  let v = mk_var("v",fst(dest_fun_ty(type_of `chacha20_bulk_regs`))) in
  let working = mk_comb(`chacha20_rounds 10`,v) in
  let transfer at gpr simd before after =
    W(fun (asl,w) ->
      let value = rhs(concl(find (fun th -> is_eq(concl th) &&
         lhand(concl th) = mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,gpr),mk_var(before,`:armstate`))) (map snd asl))) in
      FIRST_ASSUM(fun th ->
        let call = SPECL [mk_small_numeral at;gpr;simd;value] th in
        let ready = prove(lhand(concl call),REWRITE_TAC[]) in
        MP_TAC(CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (MP call ready))) THEN
      ARM_BIGSTEP_TAC CANDIDATE_CHACHA_BULK_JOIN_EXEC after THEN
      TRY (ASM_REWRITE_TAC[] THEN NO_TAC)) in
  prove
 (`!pc sp core desc src dst v plaintext link.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,176)] [(word pc,872);(core,64);(desc,24);(src,64);(dst,64)] /\
    nonoverlapping (dst,64) (word_add core (word 48),4) /\ nonoverlapping (word pc,872) (dst,64) /\
    nonoverlapping (word pc,872) (word_add core (word 48),4) /\ chacha20_bulk_fmov_contract pc
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word pc /\
            read SP s = word_add sp (word 176) /\ read X0 s = core /\ read X1 s = desc /\ read X30 s = link /\
            read (memory :> bytes64 desc) s = src /\ read (memory :> bytes64(word_add desc (word 8))) s = dst /\
            read (memory :> bytes64(word_add desc (word 16))) s = word 1 /\
            chacha20_words_at core v s /\ chacha20_words_at src plaintext s)
       (\s. read PC s = link /\ read SP s = word_add sp (word 176) /\
            chacha20_words_at dst (chacha20_xor plaintext (chacha20_block v)) s /\
            read (memory :> bytes32(word_add core (word 48))) s = word_add (chacha20_counter v) (word 1))
       (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                   X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,,
        MAYCHANGE [Q0;Q1;Q2;Q3;Q4;Q5;Q6] ,, MAYCHANGE SOME_FLAGS ,,
        MAYCHANGE [memory :> bytes(sp,176);memory :> bytes(dst,64);memory :> bytes(word_add core (word 48),4)] ,,
        MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;SOME_FLAGS;chacha20_bulk_fmov_contract;chacha20_block;CHACHA20_MEMORY_WORD_FIELDS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_CHACHA_BULK_JOIN_EXEC (1--35) THEN
  MP_TAC(SPECL [`pc:num`;v] CANDIDATE_CHACHA20_BULK_LOOP) THEN
  REWRITE_TAC[SOME_FLAGS;CHACHA20_BULK_REG_FIELDS] THEN
  ARM_BIGSTEP_TAC CANDIDATE_CHACHA_BULK_JOIN_EXEC "s36" THEN TRY (ASM_REWRITE_TAC[CHACHA20_ZX32] THEN NO_TAC) THEN
  ARM_STEPS_TAC CANDIDATE_CHACHA_BULK_JOIN_EXEC (37--40) THEN transfer 548 `X1` `Q0` "s40" "s41" THEN
  ARM_STEPS_TAC CANDIDATE_CHACHA_BULK_JOIN_EXEC (42--43) THEN transfer 560 `X14` `Q1` "s43" "s44" THEN
  ARM_STEPS_TAC CANDIDATE_CHACHA_BULK_JOIN_EXEC (45--46) THEN transfer 572 `X14` `Q2` "s46" "s47" THEN
  ARM_STEPS_TAC CANDIDATE_CHACHA_BULK_JOIN_EXEC (48--55) THEN transfer 608 `X12` `Q3` "s55" "s56" THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`core:int64`;`src:int64`;`dst:int64`;v;working;mk_var("plaintext",type_of v);`link:int64`]
     CANDIDATE_CHACHA20_BULK_XOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  REWRITE_TAC[CHACHA20_BULK_READY_FIELDS;CHACHA20_MEMORY_WORD_FIELDS;SOME_FLAGS] THEN
  ARM_BIGSTEP_TAC CANDIDATE_CHACHA_BULK_JOIN_EXEC "s57" THEN
  TRY (ASM_REWRITE_TAC[CHACHA20_ZX32;WORD_ADD_SYM] THEN NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
