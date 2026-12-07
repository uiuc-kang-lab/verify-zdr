(* Input is the little-endian number read from the complete input span at
   entry. Each iteration uses the sixteen uint32 reads of its own block. *)
let sha256_block_words = new_definition
 `sha256_block_words input i j :int32 =
    word ((input DIV 2 EXP (8 * (64*i + 4*j))) MOD 2 EXP (8*4))`;;

let sha256_words = new_definition
 `sha256_words ((a,b,c,d),(e,f,g,h)) i :int32 = EL i [a;b;c;d;e;f;g;h]`;;

let sha256_chain = new_recursive_definition num_RECURSION
 `(sha256_chain (iv:num->int32) input 0 = ((iv 0,iv 1,iv 2,iv 3),(iv 4,iv 5,iv 6,iv 7))) /\
  (sha256_chain iv input (SUC i) =
    sha256_compress_block (sha256_words (sha256_chain iv input i)) (sha256_block_words input i))`;;

let SHA256_WORDS_INITIAL = prove
 (`!v msg. sha256_work (sha256_words v) msg 0 = v`,
  REWRITE_TAC[FORALL_PAIR_THM;CONJUNCT1 sha256_work;sha256_words] THEN
  REPEAT GEN_TAC THEN CONV_TAC (DEPTH_CONV EL_CONV) THEN REFL_TAC);;

let SHA256_READS_BLOCK = prove
 (`!data k input i s. i < k /\ read (memory :> bytes(data,64*k)) s = input
     ==> sha256_reads (word_add data (word(64*i))) (sha256_block_words input i) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[sha256_reads] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[sha256_block_words;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  FIRST_X_ASSUM (SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[bytes32;READ_COMPONENT_COMPOSE;READ_BYTES_DIV;READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < k /\ j < 16 ==> MIN (64*k - (64*i + 4*j)) 4 = 4`] THEN
  REWRITE_TAC[asword;through;read]);;

let CANDIDATE_SHA256_COMPRESS_BLOCKS_CORE =
  prove(vsubst [mk_abs(`sp:int64`,candidate_core_frame),`fr:int64->armstate->armstate->bool`]
    `!pc sp obj data k iv input.
      aligned 16 sp /\ nonoverlapping (word pc,7880) (sp,176) /\
      nonoverlapping (data,64*k) (sp,176) /\ k < 2 EXP 58
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_compress_mc /\
            read PC s = word(pc+28) /\ read SP s = sp /\ C_ARGUMENTS [obj;data;word k] s /\
            sha256_state_at obj (sha256_chain iv input 0) s /\
            read (memory :> bytes(data,64*k)) s = input)
       (\s. read PC s = word(pc+7828) /\ read (memory :> bytes64 sp) s = obj /\
            sha256_regs (sha256_chain iv input k) s)
       (fr sp)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    VAL_INT64_TAC `k:num` THEN ASM_CASES_TAC `k = 0` THENL
     [ASM_REWRITE_TAC[CONJUNCT1 sha256_chain;sha256_regs;sha256_state_at] THEN
      ARM_SIM_TAC CANDIDATE_COMPRESS_EXEC (1--6); ALL_TAC] THEN
    (* Keep the entry snapshot across scratch writes. The current register
       state and X1 identify the precise prefix already compressed. *)
    ENSURES_WHILE_UP_TAC `k:num` `pc+60` `pc+7824`
     `\i s. read SP s = sp /\ read X1 s = word_add data (word(64*i)) /\
            read (memory :> bytes64 sp) s = obj /\
            read (memory :> bytes64(word_add sp (word 8))) s = word_add data (word(64*k)) /\
            read (memory :> bytes(data,64*k)) s = input /\ sha256_regs (sha256_chain iv input i) s /\
            (i = 0 \/ (read ZF s <=> i = k))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CONJUNCT1 sha256_chain;sha256_regs;sha256_state_at] THEN
      ARM_SIM_TAC CANDIDATE_COMPRESS_EXEC (1--8) THEN
      ASM_REWRITE_TAC[WORD_ADD_0;MULT_CLAUSES;word_shl;WORD_EQ_0] THEN
      CONV_TAC WORD_RULE;
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`pc:num`;`sp:int64`;`word_add data (word (64*i)):int64`;
                    `word_add data (word(64*k)):int64`;`sha256_words (sha256_chain iv input i)`;
                    `sha256_block_words input i`] CANDIDATE_SHA256_BLOCK_ROUND) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
      REWRITE_TAC[SHA256_WORDS_INITIAL;SHA256_REG_FIELDS;SOME_FLAGS] THEN
      ARM_ENSURES_SUBSUBLEMMA_TAC [CONJ (fst CANDIDATE_COMPRESS_EXEC) TRUTH] "s0" "s1" THEN
      TRY (MP_TAC(SPECL [`data:int64`;`k:num`;`input:num`;`i:num`;`s0:armstate`]
             SHA256_READS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
           DISCH_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      ASM_REWRITE_TAC[GSYM ADD1;CONJUNCT2 sha256_chain;GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; LEFT_ADD_DISTRIB; MULT_CLAUSES;
        WORD_RULE `word_add (a:int64) x = word_add a y <=> x = y`] THEN
      REWRITE_TAC[GSYM VAL_EQ; VAL_WORD;DIMINDEX_64] THEN
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < k /\ k < 2 EXP 58 ==> 64*i+64 < 2 EXP 64`;
                   ARITH_RULE `k < 2 EXP 58 ==> 64*k < 2 EXP 64`] THEN ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SHA256_REG_FIELDS] THEN ARM_SIM_TAC CANDIDATE_COMPRESS_EXEC [1];
      ASM_REWRITE_TAC[SHA256_REG_FIELDS] THEN ARM_SIM_TAC CANDIDATE_COMPRESS_EXEC [1]]);;

let CANDIDATE_SHA256_COMPRESS_BLOCKS = prove
 (`!pc sp obj data k lr iv input.
    aligned 16 sp /\ k < 2 EXP 58 /\
    nonoverlapping (word pc,7880) (sp,176) /\ nonoverlapping (word pc,7880) (obj,32) /\
    nonoverlapping (obj,32) (sp,176) /\ nonoverlapping (data,64*k) (sp,176)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_compress_mc /\
           read PC s = word pc /\ read SP s = word_add sp (word 176) /\
           C_ARGUMENTS [obj;data;word k] s /\ read X30 s = lr /\
           sha256_state_at obj (sha256_chain iv input 0) s /\
           read (memory :> bytes(data,64*k)) s = input)
      (\s. read PC s = lr /\ sha256_state_at obj (sha256_chain iv input k) s)
      (MAYCHANGE [X18] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(obj,32);memory :> bytes(sp,176)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC(C_ARGUMENTS::SHA256_MEM_FIELDS::candidate_compress_abi) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("save_" ^ fst(dest_const c)) c)
    [`X19`;`X20`;`X21`;`X22`;`X23`;`X24`;`X25`;`X26`;`X27`;`X28`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CANDIDATE_COMPRESS_EXEC (1--7) THEN
  MP_TAC(SPECL [`pc:num`;`sp:int64`;`obj:int64`;`data:int64`;`k:num`;
                `iv:num->int32`;`input:num`] CANDIDATE_SHA256_COMPRESS_BLOCKS_CORE) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;SHA256_MEM_FIELDS;SHA256_REG_FIELDS;SOME_FLAGS] THEN
  ARM_BIGSTEP_TAC CANDIDATE_COMPRESS_EXEC "s8" THEN
  ARM_STEPS_TAC CANDIDATE_COMPRESS_EXEC (9--21) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[sha256_word32]);;

(* Published 448-bit SHA-256 example. The bit length is 0x01c0 in the
   last two bytes of the second block. *)
let SHA256_CHAIN_TWO_BLOCK_EXAMPLE =
  let message = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" in
  let padded = Bytes.of_string (message ^ "\x80" ^ String.make 69 '\x00' ^ "\x01\xc0") in
  let input = mk_comb(`num_of_bytelist`,term_of_bytes padded) in
  let number = (REWRITE_CONV [num_of_bytelist] THENC
                DEPTH_CONV (WORD_RED_CONV ORELSEC NUM_RED_CONV)) input in
  prove(vsubst [input,`input:num`]
    `sha256_chain
       (\j. EL j (MAP (word:num->int32) [0x6a09e667;0xbb67ae85;0x3c6ef372;0xa54ff53a;
                                         0x510e527f;0x9b05688c;0x1f83d9ab;0x5be0cd19]))
       input 2 =
       ((word 0x248d6a61,word 0xd20638b8,word 0xe5c02693,word 0x0c3e6039),
        (word 0xa33ce459,word 0x64ff2167,word 0xf6ecedd4,word 0x19db06c1))`,
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `2 = SUC(SUC 0)`] THEN
    PURE_REWRITE_TAC[number;sha256_chain] THEN
    CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
    CONV_TAC (LAND_CONV (DEPTH_CONV (SHA256_COMPRESS_CONV [sha256_words;sha256_block_words]))) THEN
    REFL_TAC);;
