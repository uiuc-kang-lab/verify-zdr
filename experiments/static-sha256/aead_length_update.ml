(* Carry the linked AEAD length stores through the backend and back to the
   instruction after BL, for arbitrary lengths and incoming Poly1305 limbs. *)
let aead_poly_limbs = new_definition
 `aead_poly_limbs obj offset s =
    (read (memory :> bytes32(word_add obj (word offset))) s,
     read (memory :> bytes32(word_add obj (word(offset+4)))) s,
     read (memory :> bytes32(word_add obj (word(offset+8)))) s,
     read (memory :> bytes32(word_add obj (word(offset+12)))) s,
     read (memory :> bytes32(word_add obj (word(offset+16)))) s)`;;

let AEAD_PROC_IMAGE = prove
 (`!s p. aligned_bytes_loaded s p poly_proc_mc <=>
    4 divides val p /\ read (memory :> bytes(p,8)) s = num_of_bytelist poly_proc_mc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;bytelist;fst POLY_PROC_EXEC;
                                  READ_COMPONENT_COMPOSE;through;read] THEN AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
    SIMP_TAC[NUM_OF_BYTELIST_OF_NUM;MOD_LT;READ_BYTES_BOUND_ALT];
    DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM(fst POLY_PROC_EXEC)] THEN
    REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]);;

let AEAD_READ_16_WORD = prove
 (`!a s. read(memory :> bytes(a,16)) s = val(read(memory :> bytes128 a) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bytes128;READ_COMPONENT_COMPOSE;asword;through;read;VAL_WORD;DIMINDEX_128] THEN
  REWRITE_TAC[GSYM(NUM_REDUCE_CONV `8*16`);READ_BYTES_MOD_LEN]);;

let aead_length_update encrypt =
  let mc,exec,entry,pc0,size,ad,text = if encrypt then
    `aead_detached_encrypt_mc:byte list`, AEAD_ENCRYPT_LENGTH_EXEC,412,0xb44a84,572,`X22`,`X21`
    else `aead_detached_decrypt_mc:byte list`,AEAD_DETACHED_DECRYPT_EXEC,368,0xb446c0,964,`X23`,`X20` in
  let n = mk_small_numeral in
  let fix = vsubst [mc,`mc:byte list`; n entry,`entry:num`; n (entry+16),`resume:num`;
    n (0xb45060-pc0),`block:num`;n (0xb451bc-pc0),`wrapper:num`;n size,`size:num`;
    ad,`areg:(armstate,int64)component`;text,`creg:(armstate,int64)component`] in
  let goal = fix `!pc sp obj (alen:int64) (clen:int64) r0 r1 r2 r3 r4 h0 h1 h2 h3 h4.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,16)] [(word pc,size);(word(pc+block),292);(word(pc+wrapper),8);(obj,56)] /\
    nonoverlapping (word(pc+block),292) (word_add obj (word 36),20)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) mc /\ read PC s = word(pc+entry) /\
           aligned_bytes_loaded s (word(pc+block)) candidate_poly_block_mc /\
           aligned_bytes_loaded s (word(pc+wrapper)) poly_proc_mc /\
           read SP s = sp /\ read X19 s = obj /\ read areg s = alen /\ read creg s = clen /\
           aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\ aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
      (\s. read PC s = word(pc+resume) /\ aead_poly_limbs obj 36 s =
           poly1305_block (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) (word_join clen alen))
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X30] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(sp,16);memory :> bytes(word_add obj (word 36),20)] ,,
       MAYCHANGE [events])` in
  let callee = SPECL (map fix [`pc+block:num`;`obj:int64`;`sp:int64`;`word(pc+resume):int64`;
    `word_join (clen:int64) (alen:int64):int128`;`r0:int32`;`r1:int32`;`r2:int32`;`r3:int32`;`r4:int32`;
    `h0:int32`;`h1:int32`;`h2:int32`;`h3:int32`;`h4:int32`]) CANDIDATE_POLY1305_PROC_BLOCK in
  let callee = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[GSYM ADD_ASSOC] callee) in
  let th = MP callee (ASSUME(lhand(concl callee))) in
  prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;aead_poly_limbs;PAIR_EQ] THEN
    CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC (el 1 (snd(strip_comb(concl th)))) THEN
    CONJ_TAC THENL [REWRITE_TAC[SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN CONJ_TAC THENL
     [REWRITE_TAC[SOME_FLAGS;AEAD_POLY_BLOCK_IMAGE;AEAD_PROC_IMAGE] THEN ENSURES_INIT_TAC "s0" THEN
      ARM_STEPS_TAC exec (1--4) THEN MP_TAC(READ_MEMORY_MERGE_CONV 1 `read(memory :> bytes128 sp) s4`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[AEAD_READ_16_WORD];
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(rand(concl th)) THEN
      CONJ_TAC THENL [REWRITE_TAC[SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC th]]);;

let CANDIDATE_AEAD_ENCRYPT_LENGTH_UPDATE = aead_length_update true;;
let CANDIDATE_AEAD_DECRYPT_LENGTH_UPDATE = aead_length_update false;;

let CANDIDATE_AEAD_ENCRYPT_LENGTH_MOD = poly1305_machine_block_mod
  CANDIDATE_AEAD_ENCRYPT_LENGTH_UPDATE `word_join (clen:int64) (alen:int64):int128`;;
let CANDIDATE_AEAD_DECRYPT_LENGTH_MOD = poly1305_machine_block_mod
  CANDIDATE_AEAD_DECRYPT_LENGTH_UPDATE `word_join (clen:int64) (alen:int64):int128`;;
