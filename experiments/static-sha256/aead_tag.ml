(* Detached decryption compares the computed Poly1305 tag with the supplied
   tag a byte at a time. Each comparison calls the actual volatile-u8 helper. *)
let aead_detached_decrypt_mc = define_assert_word_list "aead_detached_decrypt_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_AEAD_DETACHED_DECRYPT_BIN")))
  [
    0xd102c3ff; 0xa9057bfd; 0xa9066ffc; 0xa90767fa; 0xa9085ff8; 0xa90957f6;
    0xa90a4ff4; 0x910143fd; 0xb27057e8; 0xaa0003f3; 0xf29ff7e8; 0xeb08009f;
    0x540002e9; 0x9100e260; 0x97fffd92; 0xaa1303e0; 0xb9003a7f; 0xb9003e7f;
    0xb900427f; 0xb900467f; 0xb9004a7f; 0xb9004e7f; 0xb900527f; 0xb900567f;
    0xb9005a7f; 0xb9005e7f; 0xb900627f; 0xb900667f; 0xb9006a7f; 0xb9006e7f;
    0xb900727f; 0xb900767f; 0x94000302; 0x52800036; 0x140000c6; 0xaa0503f6;
    0xaa0403f4; 0xaa0303f5; 0xaa0203f7; 0xaa0103f8; 0xf100405f; 0x92400c5a;
    0x927ce859; 0x54000123; 0x927ceafb; 0xaa1803e1; 0xaa1303e0; 0x9100403c;
    0x9400028f; 0xf100437b; 0xaa1c03e1; 0x54ffff61; 0xb40001da; 0x52800208;
    0x2a1f03e1; 0xcb1a0102; 0x910003e8; 0x8b1a0100; 0x94012302; 0x910003e0;
    0x8b190301; 0x92400ee2; 0x9401229a; 0x910003e1; 0xaa1303e0; 0x9400027e;
    0xf100429f; 0x92400e99; 0x927c8698; 0x54000123; 0x927c869a; 0xaa1503e1;
    0xaa1303e0; 0x9100403b; 0x94000275; 0xf100435a; 0xaa1b03e1; 0x54ffff61;
    0xb40001d9; 0x52800208; 0x2a1f03e1; 0xcb190102; 0x910003e8; 0x8b190100;
    0x940122e8; 0x910003e0; 0x8b1802a1; 0x92400e82; 0x94012280; 0x910003e1;
    0xaa1303e0; 0x94000264; 0x910003e1; 0xaa1303e0; 0xa90053f7; 0x94000260;
    0xad400660; 0x910003e0; 0xf9401a68; 0x3dc00a62; 0xf9001be8; 0xd10043a8;
    0xad0007e0; 0x3d800be2; 0x94000249; 0x385f03a8; 0x394002c9; 0x6b09011f;
    0x1a9f17e0; 0x9400072d; 0x385f13a8; 0x394006c9; 0x2a0003f7; 0x6b09011f;
    0x1a9f17e0; 0x94000727; 0x385f23a8; 0x39400ac9; 0x0a0002f8; 0x6b09011f;
    0x1a9f17e0; 0x94000721; 0x385f33a8; 0x39400ec9; 0x2a0003f7; 0x6b09011f;
    0x1a9f17e0; 0x9400071b; 0x385f43a8; 0x394012c9; 0x0a0002ea; 0x0a0a0318;
    0x6b09011f; 0x1a9f17e0; 0x94000714; 0x385f53a8; 0x394016c9; 0x2a0003f7;
    0x6b09011f; 0x1a9f17e0; 0x9400070e; 0x385f63a8; 0x39401ac9; 0x0a0002f7;
    0x6b09011f; 0x1a9f17e0; 0x94000708; 0x385f73a8; 0x39401ec9; 0x0a0002ea;
    0x0a0a0318; 0x6b09011f; 0x1a9f17e0; 0x94000701; 0x385f83a8; 0x394022c9;
    0x2a0003f7; 0x6b09011f; 0x1a9f17e0; 0x940006fb; 0x385f93a8; 0x394026c9;
    0x0a0002f7; 0x6b09011f; 0x1a9f17e0; 0x940006f5; 0x385fa3a8; 0x39402ac9;
    0x0a0002f7; 0x6b09011f; 0x1a9f17e0; 0x940006ef; 0x385fb3a8; 0x39402ec9;
    0x0a0002ea; 0x0a0a0318; 0x6b09011f; 0x1a9f17e0; 0x940006e8; 0x385fc3a8;
    0x394032c9; 0x2a0003f7; 0x6b09011f; 0x1a9f17e0; 0x940006e2; 0x385fd3a8;
    0x394036c9; 0x0a0002f7; 0x6b09011f; 0x1a9f17e0; 0x940006dc; 0x385fe3a8;
    0x39403ac9; 0x0a0002f7; 0x6b09011f; 0x1a9f17e0; 0x940006d6; 0x385ff3a8;
    0x39403ec9; 0x0a0002f6; 0x6b09011f; 0x1a9f17e0; 0x940006d0; 0x0a0002c8;
    0x0a080308; 0x12000100; 0x940006cc; 0x72001c08; 0x1a9f17f6; 0x340000a8;
    0x9100e260; 0xaa1503e1; 0xaa1403e2; 0x940000b0; 0x9100e260; 0x97fffcc9;
    0xb9003a7f; 0xb9003e7f; 0xb900427f; 0xb900467f; 0xb9004a7f; 0xb9004e7f;
    0xb900527f; 0xb900567f; 0xb9005a7f; 0xb9005e7f; 0xb900627f; 0xb900667f;
    0xb9006a7f; 0xb9006e7f; 0xb900727f; 0xb900767f; 0x2a1603e0; 0xa94a4ff4;
    0xa94957f6; 0xa9485ff8; 0xa94767fa; 0xa9466ffc; 0xa9457bfd; 0x9102c3ff;
    0xd65f03c0;
  ];;
let AEAD_DETACHED_DECRYPT_EXEC = ARM_MK_EXEC_RULE aead_detached_decrypt_mc;;

let aead_black_box_mc = define_assert_word_list "aead_black_box_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_DALEK_BLACK_BOX_BIN")))
  [0xd10043ff;0x390033e0;0x394033e0;0x910043ff;0xd65f03c0];;
let AEAD_BLACK_BOX_EXEC = ARM_MK_EXEC_RULE aead_black_box_mc;;

let CANDIDATE_AEAD_COMPARE_BYTE = prove
 (`!pc sp lr x. aligned 16 sp /\ nonoverlapping (word_add (word_sub sp (word 16)) (word 12),1) (word pc,20)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_black_box_mc /\
           read PC s = word pc /\ read SP s = sp /\ read X30 s = lr /\ read X0 s = x)
      (\s. read PC s = lr /\ read SP s = sp /\ read X0 s = word_and x (word 255))
      (MAYCHANGE [PC;SP;X0] ,, MAYCHANGE [memory :> bytes(word_add (word_sub sp (word 16)) (word 12),1)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC AEAD_BLACK_BOX_EXEC (1--5) THEN
  REPEAT CONJ_TAC THEN (CONV_TAC WORD_RULE ORELSE BITBLAST_TAC));;

let AEAD_COMPARE_BYTE_IMAGE = prove
 (`!s p. aligned_bytes_loaded s p aead_black_box_mc <=>
    4 divides val p /\ read (memory :> bytes(p,20)) s = num_of_bytelist aead_black_box_mc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;bytelist;fst AEAD_BLACK_BOX_EXEC;
                                  READ_COMPONENT_COMPOSE;through;read] THEN AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
    SIMP_TAC[NUM_OF_BYTELIST_OF_NUM;MOD_LT;READ_BYTES_BOUND_ALT];
    DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM(fst AEAD_BLACK_BOX_EXEC)] THEN
    REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]);;

let AEAD_TAG_OCTETS =
  let field i = vsubst [mk_small_numeral(8*i),`n:num`]
    `(word_subword (a:int128) (n,8):byte) = word_subword (b:int128) (n,8)` in
  GEN_ALL(prove(mk_iff(`a:int128 = b`,list_mk_conj(map field (0--15))),
    ONCE_REWRITE_TAC[WORD_EQ_BITS_ALT] THEN REWRITE_TAC[BIT_WORD_SUBWORD;DIMINDEX_8;DIMINDEX_128] THEN
    CONV_TAC (DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC CONJ_ACI_RULE));;

let CANDIDATE_AEAD_TAG_MATCH = prove
 (`!pc sp actual tag a b.
    aligned 16 sp /\
    ALLPAIRS nonoverlapping [(word_add (word_sub sp (word 16)) (word 12),1)]
      [(word pc,964);(word(pc+7784),20);(actual,16);(tag,16)]
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\
           aligned_bytes_loaded s (word(pc+7784)) aead_black_box_mc /\
           read PC s = word(pc+420) /\ read SP s = sp /\
           read X29 s = word_add actual (word 16) /\ read X22 s = tag /\
           read (memory :> bytes128 actual) s = a /\ read (memory :> bytes128 tag) s = b)
      (\s. read PC s = word(pc+828) /\ read SP s = sp /\ read X0 s = word(bitval(a = b)))
      (MAYCHANGE [PC;SP;X0;X8;X9;X10;X22;X23;X24;X30] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add (word_sub sp (word 16)) (word 12),1)])`,
  let choice = prove
   (`!p. (if ~p then word 0 else word 1):N word = word(bitval p)`,
    GEN_TAC THEN BOOL_CASES_TAC `p:bool` THEN REWRITE_TAC[BITVAL_CLAUSES]) in
  let both = prove
   (`!p q. word_and (word(bitval p):N word) (word(bitval q)) = word(bitval(p /\ q))`,
    REPEAT GEN_TAC THEN MAP_EVERY BOOL_CASES_TAC [`p:bool`;`q:bool`] THEN
    REWRITE_TAC[BITVAL_CLAUSES;WORD_AND_0;WORD_AND_REFL]) in
  let mask ty n =
    let goal = inst [ty,`:N`] (vsubst [mk_small_numeral n,`n:num`]
      `!p. word_and (word(bitval p):N word) (word n) = word(bitval p)`) in
    prove(goal,GEN_TAC THEN BOOL_CASES_TAC `p:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV) in
  let cmp = prove
   (`!x y:byte. (word_zx (word_zx (word_zx x:int32):int64):int32) =
                 word_zx (word_zx (word_zx y:int32):int64) <=> x = y`,
    REPEAT GEN_TAC THEN BITBLAST_TAC) in
  let segments = [5;6;6;6;7;6;6;7;6;6;6;7;6;6;6;6;4] in
  let rec execute i offset = function
    | [] -> ALL_TAC
    | n::ns ->
      let j = i+n and next = offset+4*n in
      let ret = vsubst [mk_small_numeral next,`n:num`] `word(pc+n):int64` in
      let step k =
        let state = "s" ^ string_of_int k in
        ARM_VERBOSE_SUBSTEP_TAC AEAD_DETACHED_DECRYPT_EXEC [CONJ (fst AEAD_BLACK_BOX_EXEC) TRUTH] state THEN
        DISCARD_OLDSTATE_TAC state THEN CLARIFY_TAC in
      EVERY(map step ((i+1)--j)) THEN
      MP_TAC(SPECL [`pc+7784`;`sp:int64`;ret;mk_comb(`read X0:armstate->int64`,mk_var("s" ^ string_of_int j,`:armstate`))]
                   CANDIDATE_AEAD_COMPARE_BYTE) THEN ASM_REWRITE_TAC[AEAD_COMPARE_BYTE_IMAGE] THEN
      ARM_BIGSTEP_TAC AEAD_DETACHED_DECRYPT_EXEC ("s" ^ string_of_int (j+1)) THEN
      TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN execute (j+1) next ns in
  REPEAT GEN_TAC THEN REWRITE_TAC[AEAD_COMPARE_BYTE_IMAGE;ALL;ALLPAIRS;SOME_FLAGS;READ_MEMORY_BYTESIZED_UNSPLIT;
                                  GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN REWRITE_TAC(!simulation_precanon_thms) THEN
  ENSURES_INIT_TAC "s0" THEN execute 0 420 segments THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [AEAD_TAG_OCTETS] THEN
  REWRITE_TAC (VAL_WORD_SUB_EQ_0::VAL_EQ::choice::WORD_ZX_BITVAL::both::cmp::
    (map (uncurry mask) [`:64`,255;`:32`,255;`:64`,1;`:32`,1])) THEN
  CONV_TAC (DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC CONJ_ACI_RULE);;

(* Only a successful tag comparison reaches the in-place payload
   transformation. On mismatch the next instruction is the common cleanup. *)
let CANDIDATE_AEAD_TAG_ROUTE = prove
 (`!pc ctx dst len matchtag.
    ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\
           read PC s = word(pc+828) /\ read X0 s = word(bitval matchtag) /\
           read X19 s = ctx /\ read X21 s = dst /\ read X20 s = len)
      (\s. if matchtag then
             read PC s = word(pc+1556) /\ read X30 s = word(pc+856) /\ read X22 s = word 0 /\
             C_ARGUMENTS [word_add ctx (word 56);dst;len] s
           else read PC s = word(pc+856) /\ read X22 s = word 1)
      (MAYCHANGE [PC;X0;X1;X2;X8;X22;X30] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN ASM_CASES_TAC `matchtag:bool` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THENL
   [ARM_SIM_TAC AEAD_DETACHED_DECRYPT_EXEC (1--7);ARM_SIM_TAC AEAD_DETACHED_DECRYPT_EXEC (1--3)]);;
