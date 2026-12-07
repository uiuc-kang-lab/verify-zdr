(* The final Poly1305 input in IETF ChaCha20-Poly1305 is the two 64-bit
   little-endian byte lengths. Follow the linked caller stores and BL. *)
let aead_detached_encrypt_mc = define_word_list "aead_detached_encrypt_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_AEAD_DETACHED_ENCRYPT_BIN")));;
let AEAD_ENCRYPT_LENGTH_EXEC =
  cipher_caller_exec aead_detached_encrypt_mc "aead_encrypt_length_mc" 412 16;;
let poly_proc_mc = define_word_list "poly_proc_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_POLY_PROC_BIN")));;
let POLY_PROC_EXEC = ARM_MK_EXEC_RULE poly_proc_mc;;

let aead_length_block encrypt =
  let mc,exec,start,target,size,ad,text =
    if encrypt then `aead_detached_encrypt_mc:byte list`,AEAD_ENCRYPT_LENGTH_EXEC,
      412,0xb451bc-0xb44a84,572,`X22`,`X21`
    else `aead_detached_decrypt_mc:byte list`,AEAD_DETACHED_DECRYPT_EXEC,
      368,0xb451bc-0xb446c0,964,`X23`,`X20` in
  let goal = vsubst
    [mc,`mc:byte list`;mk_small_numeral start,`start:num`;mk_small_numeral(start+16),`after:num`;
     mk_small_numeral size,`size:num`;mk_small_numeral target,`target:num`;
     ad,`areg:(armstate,int64)component`;text,`creg:(armstate,int64)component`]
    `!pc sp ctx (alen:int64) (clen:int64). aligned 16 sp /\ nonoverlapping (sp,16) (word pc,size)
     ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) mc /\ read PC s = word(pc+start) /\
          read SP s = sp /\ read X19 s = ctx /\ read areg s = alen /\ read creg s = clen)
     (\s. read PC s = word(pc+target) /\ read X30 s = word(pc+after) /\
          read X0 s = ctx /\ read X1 s = sp /\
          read (memory :> bytes128 sp) s = word_join clen alen)
     (MAYCHANGE [PC;X0;X1;X30] ,, MAYCHANGE [memory :> bytes(sp,16)] ,, MAYCHANGE [events])` in
  prove(goal, REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC exec (1--4) THEN
    MP_TAC(READ_MEMORY_MERGE_CONV 1 `read (memory :> bytes128 sp) s4`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_AEAD_ENCRYPT_LENGTH_BLOCK = aead_length_block true;;
let CANDIDATE_AEAD_DECRYPT_LENGTH_BLOCK = aead_length_block false;;

let CANDIDATE_POLY1305_FULL_BLOCK_CALL = prove
 (`!pc ctx data lr.
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) poly_proc_mc /\ read PC s = word pc /\
          read X0 s = ctx /\ read X1 s = data /\ read X30 s = lr)
     (\s. read PC s = word_sub (word pc) (word 348) /\ read X0 s = ctx /\
          read X1 s = data /\ read X2 s = word 0 /\ read X30 s = lr)
     (MAYCHANGE [PC;X2] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC POLY_PROC_EXEC (1--2) THEN
  REWRITE_TAC[WORD_ADD;GSYM(WORD_REDUCE_CONV `word_neg(word 348:int64)`)] THEN CONV_TAC WORD_RULE);;

let AEAD_POLY_BLOCK_IMAGE = prove
 (`!s p. aligned_bytes_loaded s p candidate_poly_block_mc <=>
    4 divides val p /\ read (memory :> bytes(p,292)) s = num_of_bytelist candidate_poly_block_mc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;bytelist;fst CANDIDATE_POLY_BLOCK_EXEC;
                                  READ_COMPONENT_COMPOSE;through;read] THEN AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
    SIMP_TAC[NUM_OF_BYTELIST_OF_NUM;MOD_LT;READ_BYTES_BOUND_ALT];
    DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM(fst CANDIDATE_POLY_BLOCK_EXEC)] THEN
    REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]);;

(* Link the tail branch with compute_block, retaining its complete caller
   frame and its arbitrary 128-bit data and five-limb inputs. *)
let CANDIDATE_POLY1305_PROC_BLOCK = prove
 (`!pc obj data lr (m:int128) r0 r1 r2 r3 r4 h0 h1 h2 h3 h4.
    nonoverlapping (word pc,292) (word_add obj (word 36),20)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_poly_block_mc /\
          aligned_bytes_loaded s (word(pc+348)) poly_proc_mc /\ read PC s = word(pc+348) /\
          read X0 s = obj /\ read X1 s = data /\ read X30 s = lr /\
          read (memory :> bytes(data,16)) s = val m /\
          read (memory :> bytes32(word_add obj (word 16))) s = r0 /\
          read (memory :> bytes32(word_add obj (word 20))) s = r1 /\
          read (memory :> bytes32(word_add obj (word 24))) s = r2 /\
          read (memory :> bytes32(word_add obj (word 28))) s = r3 /\
          read (memory :> bytes32(word_add obj (word 32))) s = r4 /\
          read (memory :> bytes32(word_add obj (word 36))) s = h0 /\
          read (memory :> bytes32(word_add obj (word 40))) s = h1 /\
          read (memory :> bytes32(word_add obj (word 44))) s = h2 /\
          read (memory :> bytes32(word_add obj (word 48))) s = h3 /\
          read (memory :> bytes32(word_add obj (word 52))) s = h4)
     (\s. read PC s = lr /\ (read (memory :> bytes32(word_add obj (word 36))) s,read (memory :> bytes32(word_add obj (word 40))) s,read (memory :> bytes32(word_add obj (word 44))) s,read (memory :> bytes32(word_add obj (word 48))) s,read (memory :> bytes32(word_add obj (word 52))) s) = poly1305_block (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) m)
     (MAYCHANGE [PC;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(word_add obj (word 36),20)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let callee = SPECL [`pc:num`;`obj:int64`;`data:int64`;`lr:int64`;`m:int128`;
    `r0:int32`;`r1:int32`;`r2:int32`;`r3:int32`;`r4:int32`;
    `h0:int32`;`h1:int32`;`h2:int32`;`h3:int32`;`h4:int32`] CANDIDATE_POLY1305_BLOCK in
  let th = MP callee (ASSUME (lhand(concl callee))) in
  MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC (el 1 (snd(strip_comb(concl th)))) THEN
  CONJ_TAC THENL [REWRITE_TAC[SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;CONJ_TAC THENL [ALL_TAC;ACCEPT_TAC th]] THEN
  ABBREV_TAC `wrapper = pc+348` THEN REWRITE_TAC[SOME_FLAGS;AEAD_POLY_BLOCK_IMAGE] THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC POLY_PROC_EXEC (1--2) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "wrapper" THEN REWRITE_TAC[WORD_ADD;GSYM(WORD_REDUCE_CONV `word_neg(word 348:int64)`)] THEN
  CONV_TAC WORD_RULE);;
