(* ApplyBlocksCtx carries its column and diagonal intermediate values in
   different register sets from the single-block backend. *)
let candidate_chacha_apply_mc = define_word_list "candidate_chacha_apply_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CHACHA_APPLY_BIN")));;

let CANDIDATE_CHACHA_BULK_ROUNDS_EXEC =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` candidate_chacha_apply_mc) in
  let _,prefix,exec = mk_sublist_of_mc "candidate_chacha_bulk_rounds_mc" candidate_chacha_apply_mc (`0`,`532`) size in
  let loaded = UNDISCH(SPEC_ALL(REWRITE_RULE[ADD_CLAUSES]
    (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_chacha_apply_mc prefix 0))) in
  let decoded = Array.make (dest_small_numeral(rhs(concl size))) None in
  Array.iteri (fun i -> function None -> () | Some th ->
    decoded.(i) <- Some(GENL [`s:armstate`;`pc:num`]
      (DISCH_ALL(MATCH_MP (SPECL [`s:armstate`;`pc:num`] th) loaded)))) (snd exec);
  size,decoded;;

let chacha20_bulk_regs = new_definition
 `chacha20_bulk_regs ((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)) s <=>
    read X14 s = word_zx (a0:int32) /\
    read X12 s = word_zx (a1:int32) /\
    read X13 s = word_zx (a2:int32) /\
    read X24 s = word_zx (a3:int32) /\
    read X15 s = word_zx (b0:int32) /\
    read X16 s = word_zx (b1:int32) /\
    read X28 s = word_zx (b2:int32) /\
    read X25 s = word_zx (b3:int32) /\
    read X1 s = word_zx (c0:int32) /\
    read X2 s = word_zx (c1:int32) /\
    read X26 s = word_zx (c2:int32) /\
    read X23 s = word_zx (c3:int32) /\
    read X30 s = word_zx (d0:int32) /\
    read X6 s = word_zx (d1:int32) /\
    read X27 s = word_zx (d2:int32) /\
    read X22 s = word_zx (d3:int32)`;;

let chacha20_bulk_column_regs = new_definition
 `chacha20_bulk_column_regs ((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)) s <=>
    read X17 s = word_zx (a0:int32) /\
    read X18 s = word_zx (a1:int32) /\
    read X8 s = word_zx (a2:int32) /\
    read X14 s = word_zx (a3:int32) /\
    read X16 s = word_zx (b0:int32) /\
    read X23 s = word_zx (b1:int32) /\
    read X24 s = word_zx (b2:int32) /\
    read X26 s = word_zx (b3:int32) /\
    read X13 s = word_zx (c0:int32) /\
    read X12 s = word_zx (c1:int32) /\
    read X6 s = word_zx (c2:int32) /\
    read X25 s = word_zx (c3:int32) /\
    read X1 s = word_zx (d0:int32) /\
    read X22 s = word_zx (d1:int32) /\
    read X2 s = word_zx (d2:int32) /\
    read X27 s = word_zx (d3:int32)`;;

let chacha20_bulk_round_frame =
 `MAYCHANGE [PC;X0;X1;X2;X3;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
             X21;X22;X23;X24;X25;X26;X27;X28;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let CANDIDATE_CHACHA20_BULK_COLUMNS = prove
 (vsubst [chacha20_bulk_round_frame,`frame:armstate->armstate->bool`]
  `!pc v ctr. ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+140) /\
        read X21 s = ctr /\ chacha20_bulk_regs v s)
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+336) /\ read X21 s = word_sub ctr (word 1) /\
        (read ZF s <=> val ctr = 1) /\ chacha20_bulk_column_regs (chacha20_columns v) s) frame`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_columns;chacha20_quarter;LET_DEF;LET_END_DEF;
              chacha20_bulk_regs;chacha20_bulk_column_regs;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ARM_SIM_TAC CANDIDATE_CHACHA_BULK_ROUNDS_EXEC (1--49) THEN
  ASM_REWRITE_TAC (WORD_ADD_SYM::WORD_XOR_SYM::chacha20_instruction_rules));;

let CANDIDATE_CHACHA20_BULK_DIAGONALS = prove
 (vsubst [chacha20_bulk_round_frame,`frame:armstate->armstate->bool`]
  `!pc v ctr z. ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+336) /\
        read X21 s = ctr /\ (read ZF s <=> z) /\ chacha20_bulk_column_regs v s)
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+528) /\ read X21 s = ctr /\ (read ZF s <=> z) /\
        chacha20_bulk_regs (chacha20_diagonals v) s) frame`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_diagonals;chacha20_quarter;LET_DEF;LET_END_DEF;
              chacha20_bulk_regs;chacha20_bulk_column_regs;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ARM_SIM_TAC CANDIDATE_CHACHA_BULK_ROUNDS_EXEC (1--48) THEN
  ASM_REWRITE_TAC (WORD_ADD_SYM::WORD_XOR_SYM::chacha20_instruction_rules));;

let chacha20_bulk_entry_frame =
 `MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
             X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X30] ,, MAYCHANGE SOME_FLAGS ,,
  MAYCHANGE [memory :> bytes(sp,176)] ,, MAYCHANGE [events]`;;

let CANDIDATE_CHACHA20_BULK_LOAD =
  prove(vsubst [mk_abs(`sp:int64`,chacha20_bulk_entry_frame),`frame:int64->armstate->armstate->bool`]
  `!pc sp src desc count v. aligned 16 sp /\ ~(count = word 0) /\
    ALLPAIRS nonoverlapping [(sp,176)] [(src,64);(desc,24);(word pc,872)]
    ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word pc /\
        read SP s = word_add sp (word 176) /\ read X0 s = src /\ read X1 s = desc /\
        read (memory :> bytes64(word_add desc (word 16))) s = count /\ chacha20_words_at src v s)
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word(pc+140) /\
        read X21 s = word 10 /\ chacha20_bulk_regs v s) (frame sp)`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_words_at;chacha20_bulk_regs;SOME_FLAGS;ALL;ALLPAIRS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `~(val(count:int64)=0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0];ALL_TAC] THEN
  ARM_SIM_TAC CANDIDATE_CHACHA_BULK_ROUNDS_EXEC (1--35) THEN ASM_REWRITE_TAC[CHACHA20_ZX32]);;

let CHACHA20_BULK_REG_FIELDS =
  let rec expand tm =
    if fst(dest_type(type_of tm)) = "prod" then
      let th = SYM(ISPEC tm PAIR) in
      let x,y = dest_pair(rand(concl th)) in
      TRANS th (MK_COMB(AP_TERM (rator(rator(rand(concl th)))) (expand x),expand y))
    else REFL tm in
  let ty = fst(dest_fun_ty(type_of `chacha20_bulk_regs`)) in
  CONV_RULE (RAND_CONV (PURE_REWRITE_CONV[chacha20_bulk_regs]))
    (AP_THM (AP_TERM `chacha20_bulk_regs` (expand (mk_var("v",ty)))) `s:armstate`);;

let CANDIDATE_CHACHA20_BULK_ROUNDS =
  let apply th =
    MP_TAC(REWRITE_RULE[SOME_FLAGS] th) THEN MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC;REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]] in
  prove(vsubst [mk_abs(`sp:int64`,chacha20_bulk_entry_frame),`frame:int64->armstate->armstate->bool`]
  `!pc sp src desc count v. aligned 16 sp /\ ~(count = word 0) /\
    ALLPAIRS nonoverlapping [(sp,176)] [(src,64);(desc,24);(word pc,872)]
    ==> ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_apply_mc /\ read PC s = word pc /\
        read SP s = word_add sp (word 176) /\ read X0 s = src /\ read X1 s = desc /\
        read (memory :> bytes64(word_add desc (word 16))) s = count /\ chacha20_words_at src v s)
   (\s. read PC s = word(pc+532) /\ chacha20_bulk_regs (chacha20_rounds 10 v) s) (frame sp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP_TAC `10` `pc+140` `pc+528`
   `\i s. chacha20_bulk_regs (chacha20_rounds i v) s /\ read X21 s = word(10-i) /\
           (i = 0 \/ (read ZF s <=> i = 10))` THEN
  REWRITE_TAC[ARITH;SUB_0;CONJUNCT1 chacha20_rounds] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`pc:num`;`sp:int64`;`src:int64`;`desc:int64`;`count:int64`;`v:(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)`]
                  CANDIDATE_CHACHA20_BULK_LOAD) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN apply;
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
