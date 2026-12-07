(* RFC 8439 section 2.1 quarter round and section 2.3 block permutation.
   The four tuples are rows of four little-endian 32-bit words. *)
let chacha20_quarter = new_definition
 `chacha20_quarter (a:int32,b:int32,c:int32,d:int32) =
    let a = word_add a b in let d = word_rol (word_xor d a) 16 in
    let c = word_add c d in let b = word_rol (word_xor b c) 12 in
    let a = word_add a b in let d = word_rol (word_xor d a) 8 in
    let c = word_add c d in let b = word_rol (word_xor b c) 7 in
    (a,b,c,d)`;;

let chacha20_columns = new_definition
 `chacha20_columns ((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)) =
    let a0',b0',c0',d0' = chacha20_quarter (a0,b0,c0,d0) in
    let a1',b1',c1',d1' = chacha20_quarter (a1,b1,c1,d1) in
    let a2',b2',c2',d2' = chacha20_quarter (a2,b2,c2,d2) in
    let a3',b3',c3',d3' = chacha20_quarter (a3,b3,c3,d3) in
    ((a0',a1',a2',a3'),(b0',b1',b2',b3'),(c0',c1',c2',c3'),(d0',d1',d2',d3'))`;;

let chacha20_diagonals = new_definition
 `chacha20_diagonals ((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)) =
    let a0',b1',c2',d3' = chacha20_quarter (a0,b1,c2,d3) in
    let a1',b2',c3',d0' = chacha20_quarter (a1,b2,c3,d0) in
    let a2',b3',c0',d1' = chacha20_quarter (a2,b3,c0,d1) in
    let a3',b0',c1',d2' = chacha20_quarter (a3,b0,c1,d2) in
    ((a0',a1',a2',a3'),(b0',b1',b2',b3'),(c0',c1',c2',c3'),(d0',d1',d2',d3'))`;;

let chacha20_rounds = new_recursive_definition num_RECURSION
 `(chacha20_rounds 0 v = v) /\
  (chacha20_rounds (SUC n) v = chacha20_diagonals (chacha20_columns (chacha20_rounds n v)))`;;

let candidate_chacha_block_mc = define_word_list "candidate_chacha_block_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CHACHA_BLOCK_BIN")));;

(* Decode the scalar loop using the code bytes of the full linked symbol. *)
let CANDIDATE_CHACHA_ROUNDS_EXEC =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` candidate_chacha_block_mc) in
  let _,prefix,exec = mk_sublist_of_mc "candidate_chacha_rounds_mc" candidate_chacha_block_mc (`0`,`428`) size in
  let loaded = UNDISCH(SPEC_ALL(REWRITE_RULE[ADD_CLAUSES]
    (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_chacha_block_mc prefix 0))) in
  let decoded = Array.make (dest_small_numeral(rhs(concl size))) None in
  Array.iteri (fun i -> function None -> () | Some th ->
    decoded.(i) <- Some(GENL [`s:armstate`;`pc:num`]
      (DISCH_ALL(MATCH_MP (SPECL [`s:armstate`;`pc:num`] th) loaded)))) (snd exec);
  size,decoded;;

let chacha20_working_regs = new_definition
 `chacha20_working_regs ((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)) s <=>
    read X16 s = word_zx (a0:int32) /\
    read X7 s = word_zx (a1:int32) /\
    read X2 s = word_zx (a2:int32) /\
    read X18 s = word_zx (a3:int32) /\
    read X17 s = word_zx (b0:int32) /\
    read X6 s = word_zx (b1:int32) /\
    read X5 s = word_zx (b2:int32) /\
    read X4 s = word_zx (b3:int32) /\
    read X11 s = word_zx (c0:int32) /\
    read X3 s = word_zx (c1:int32) /\
    read X15 s = word_zx (c2:int32) /\
    read X10 s = word_zx (c3:int32) /\
    read X14 s = word_zx (d0:int32) /\
    read X13 s = word_zx (d1:int32) /\
    read X12 s = word_zx (d2:int32) /\
    read X9 s = word_zx (d3:int32)`;;

let chacha20_words_at = new_definition
 `chacha20_words_at base ((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)) s <=>
    read (memory :> bytes32(base)) s = (a0:int32) /\
    read (memory :> bytes32(word_add base (word 4))) s = (a1:int32) /\
    read (memory :> bytes32(word_add base (word 8))) s = (a2:int32) /\
    read (memory :> bytes32(word_add base (word 12))) s = (a3:int32) /\
    read (memory :> bytes32(word_add base (word 16))) s = (b0:int32) /\
    read (memory :> bytes32(word_add base (word 20))) s = (b1:int32) /\
    read (memory :> bytes32(word_add base (word 24))) s = (b2:int32) /\
    read (memory :> bytes32(word_add base (word 28))) s = (b3:int32) /\
    read (memory :> bytes32(word_add base (word 32))) s = (c0:int32) /\
    read (memory :> bytes32(word_add base (word 36))) s = (c1:int32) /\
    read (memory :> bytes32(word_add base (word 40))) s = (c2:int32) /\
    read (memory :> bytes32(word_add base (word 44))) s = (c3:int32) /\
    read (memory :> bytes32(word_add base (word 48))) s = (d0:int32) /\
    read (memory :> bytes32(word_add base (word 52))) s = (d1:int32) /\
    read (memory :> bytes32(word_add base (word 56))) s = (d2:int32) /\
    read (memory :> bytes32(word_add base (word 60))) s = (d3:int32)`;;

let chacha20_round_frame =
 `MAYCHANGE [PC;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
  MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let chacha20_rotate_rules = map (fun n ->
  let th = ISPECL [`x:int32`;mk_small_numeral n] WORD_ROL_ROR in
  GEN `x:int32` (CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[DIMINDEX_32] th))) [16;12;8;7];;

let CHACHA20_ZX32 = prove
 (`!x:int32. word_zx (word_zx x:int64):int32 = x`,
  SIMP_TAC[WORD_ZX_ZX;DIMINDEX_32;DIMINDEX_64;ARITH]);;

let chacha20_instruction_rules = CHACHA20_ZX32 :: WORD_REDUCE_CONV `val(word 1:int64)` ::
  (map (fun i ->
     GEN `x:int32` (CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[DIMINDEX_32]
       (ISPECL [`x:int32`;mk_small_numeral i] WORD_SUBWORD_JOIN_SELF)))) [16;20;24;25])
  @ chacha20_rotate_rules;;

let CANDIDATE_CHACHA20_COLUMNS = prove
 (vsubst [chacha20_round_frame,`frame:armstate->armstate->bool`]
  `!pc v ctr. ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_block_mc /\ read PC s = word(pc+36) /\
        read X8 s = ctr /\ chacha20_working_regs v s)
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_block_mc /\ read PC s = word(pc+232) /\ read X8 s = word_sub ctr (word 1) /\
        (read ZF s <=> val ctr = 1) /\ chacha20_working_regs (chacha20_columns v) s) frame`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_columns;chacha20_quarter;LET_DEF;LET_END_DEF;
              chacha20_working_regs;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ARM_SIM_TAC CANDIDATE_CHACHA_ROUNDS_EXEC (1--49) THEN
  ASM_REWRITE_TAC (WORD_ADD_SYM::WORD_XOR_SYM::chacha20_instruction_rules));;

let CANDIDATE_CHACHA20_DIAGONALS = prove
 (vsubst [chacha20_round_frame,`frame:armstate->armstate->bool`]
  `!pc v ctr z. ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_block_mc /\ read PC s = word(pc+232) /\
        read X8 s = ctr /\ (read ZF s <=> z) /\ chacha20_working_regs v s)
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_block_mc /\ read PC s = word(pc+424) /\ read X8 s = ctr /\ (read ZF s <=> z) /\
        chacha20_working_regs (chacha20_diagonals v) s) frame`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_diagonals;chacha20_quarter;LET_DEF;LET_END_DEF;
              chacha20_working_regs;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ARM_SIM_TAC CANDIDATE_CHACHA_ROUNDS_EXEC (1--48) THEN
  ASM_REWRITE_TAC (WORD_ADD_SYM::WORD_XOR_SYM::chacha20_instruction_rules));;

let CANDIDATE_CHACHA20_LOAD = prove
 (vsubst [chacha20_round_frame,`frame:armstate->armstate->bool`]
  `!pc src v. ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_block_mc /\ read PC s = word pc /\
        read X0 s = src /\ chacha20_words_at src v s)
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_block_mc /\ read PC s = word(pc+36) /\ read X8 s = word 10 /\ chacha20_working_regs v s) frame`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_words_at;chacha20_working_regs;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN ARM_SIM_TAC CANDIDATE_CHACHA_ROUNDS_EXEC (1--9));;

let CHACHA20_REG_FIELDS =
  let rec expand tm =
    if fst(dest_type(type_of tm)) = "prod" then
      let th = SYM(ISPEC tm PAIR) in
      let x,y = dest_pair(rand(concl th)) in
      TRANS th (MK_COMB(AP_TERM (rator(rator(rand(concl th)))) (expand x),expand y))
    else REFL tm in
  let ty = fst(dest_fun_ty(type_of `chacha20_working_regs`)) in
  CONV_RULE (RAND_CONV (PURE_REWRITE_CONV[chacha20_working_regs]))
    (AP_THM (AP_TERM `chacha20_working_regs` (expand (mk_var("v",ty)))) `s:armstate`);;

let CANDIDATE_CHACHA20_ROUNDS =
  let apply th =
    MP_TAC(REWRITE_RULE[SOME_FLAGS] th) THEN MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC;REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]] in
  prove(vsubst [chacha20_round_frame,`frame:armstate->armstate->bool`]
  `!pc src v. ensures arm
   (\s. aligned_bytes_loaded s (word pc) candidate_chacha_block_mc /\ read PC s = word pc /\
        read X0 s = src /\ chacha20_words_at src v s)
   (\s. read PC s = word(pc+428) /\ chacha20_working_regs (chacha20_rounds 10 v) s) frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_UP_TAC `10` `pc+36` `pc+424`
   `\i s. chacha20_working_regs (chacha20_rounds i v) s /\ read X8 s = word(10-i) /\
           (i = 0 \/ (read ZF s <=> i = 10))` THEN
  REWRITE_TAC[ARITH;SUB_0;CONJUNCT1 chacha20_rounds] THEN REPEAT CONJ_TAC THENL
   [apply (SPECL [`pc:num`;`src:int64`;`v:(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)`]
                  CANDIDATE_CHACHA20_LOAD);
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `word_sub (word(10-i)) (word 1):int64 = word(10-(i+1)) /\
                 (val(word(10-i):int64) = 1 <=> i+1 = 10)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `10-i = 1+(10-(i+1))` (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
         [ASM_ARITH_TAC;CONV_TAC WORD_RULE];
        ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `10-i < 2 EXP 64`] THEN ASM_ARITH_TAC];ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc+232`
      `\s. chacha20_working_regs (chacha20_columns (chacha20_rounds i v)) s /\
           read X8 s = word(10-(i+1)) /\ (read ZF s <=> i+1=10)` THEN CONJ_TAC THENL
     [apply (SPECL [`pc:num`;`chacha20_rounds i v`;`word(10-i):int64`] CANDIDATE_CHACHA20_COLUMNS);
      REWRITE_TAC[GSYM ADD1;CONJUNCT2 chacha20_rounds] THEN
      apply (SPECL [`pc:num`;`chacha20_columns (chacha20_rounds i v)`;`word(10-SUC i):int64`;`SUC i=10`]
        CANDIDATE_CHACHA20_DIAGONALS)];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(i=0) /\ ~(i=10)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[CHACHA20_REG_FIELDS] THEN ARM_SIM_TAC CANDIDATE_CHACHA_ROUNDS_EXEC [1];
    REWRITE_TAC[ARITH;CHACHA20_REG_FIELDS] THEN ARM_SIM_TAC CANDIDATE_CHACHA_ROUNDS_EXEC [1]]);;
(* RFC 8439 section 2.3 adds the original state word-by-word after the ten double rounds. *)
let chacha20_feedforward = new_definition
 `chacha20_feedforward ((a0,a1,a2,a3),(b0,b1,b2,b3),(c0,c1,c2,c3),(d0,d1,d2,d3)) ((a0',a1',a2',a3'),(b0',b1',b2',b3'),(c0',c1',c2',c3'),(d0',d1',d2',d3')) =
    ((word_add (a0:int32) a0',word_add (a1:int32) a1',word_add (a2:int32) a2',word_add (a3:int32) a3'),(word_add (b0:int32) b0',word_add (b1:int32) b1',word_add (b2:int32) b2',word_add (b3:int32) b3'),(word_add (c0:int32) c0',word_add (c1:int32) c1',word_add (c2:int32) c2',word_add (c3:int32) c3'),(word_add (d0:int32) d0',word_add (d1:int32) d1',word_add (d2:int32) d2',word_add (d3:int32) d3'))`;;

let chacha20_block = new_definition
 `chacha20_block v = chacha20_feedforward v (chacha20_rounds 10 v)`;;

let chacha20_ietf_state = new_definition
 `chacha20_ietf_state (key:num->int32) (counter:int32) (nonce:num->int32) =
    (((word 0x61707865:int32),(word 0x3320646e:int32),(word 0x79622d32:int32),(word 0x6b206574:int32)),
     (key 0,key 1,key 2,key 3),(key 4,key 5,key 6,key 7),
     (counter,nonce 0,nonce 1,nonce 2))`;;

let CHACHA20_RFC8439_QUARTER = prove
 (`chacha20_quarter (word 0x11111111,word 0x01020304,word 0x9b8d6f43,word 0x01234567) =
    (word 0xea2a92f4,word 0xcb1cf8ce,word 0x4581472e,word 0x5881c4bb)`,
  REWRITE_TAC[chacha20_quarter;LET_DEF;LET_END_DEF] THEN CONV_TAC WORD_REDUCE_CONV);;

let CHACHA20_RFC8439_BLOCK =
  let initial = `chacha20_ietf_state
    (\i. EL i (MAP (word:num->int32) [0x03020100;0x07060504;0x0b0a0908;0x0f0e0d0c;
                                    0x13121110;0x17161514;0x1b1a1918;0x1f1e1d1c])) (word 1)
    (\i. EL i (MAP (word:num->int32) [0x09000000;0x4a000000;0]))` in
  let init = (REWRITE_CONV[chacha20_ietf_state;MAP] THENC DEPTH_CONV EL_CONV) initial in
  let input = rhs(concl init) in
  let at n = list_mk_comb(`chacha20_rounds`,[mk_small_numeral n;input]) in
  let step state n =
    (GEN_REWRITE_CONV (RATOR_CONV o RAND_CONV) [num_CONV(mk_small_numeral n)] THENC
     REWRITE_CONV [CONJUNCT2 chacha20_rounds;state] THENC
     RAND_CONV(REWRITE_CONV[chacha20_columns;chacha20_quarter;LET_DEF;LET_END_DEF] THENC WORD_REDUCE_CONV) THENC
     REWRITE_CONV[chacha20_diagonals;chacha20_quarter;LET_DEF;LET_END_DEF] THENC WORD_REDUCE_CONV) (at n) in
  let permuted = List.fold_left step (REWRITE_CONV[CONJUNCT1 chacha20_rounds] (at 0)) (1--10) in
  prove(vsubst [initial,`v:(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)#(int32#int32#int32#int32)`]
    `chacha20_block v =
       ((word 0xe4e7f110,word 0x15593bd1,word 0x1fdd0f50,word 0xc47120a3),
        (word 0xc7f4d1c7,word 0x0368c033,word 0x9aaa2204,word 0x4e6cd4c3),
        (word 0x466482d2,word 0x09aa9f07,word 0x05d7c214,word 0xa2028bd9),
        (word 0xd19c12b5,word 0xb94e16de,word 0xe883d0cb,word 0x4e3c50a2))`,
    REWRITE_TAC[init;chacha20_block;permuted;chacha20_feedforward] THEN CONV_TAC WORD_REDUCE_CONV);;
