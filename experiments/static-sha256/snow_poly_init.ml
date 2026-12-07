(* The initial stream is asked to xor 32 zero bytes. Both callers explicitly
   clear that buffer and the cursor before entering apply_keystream. *)
let CANDIDATE_SNOW_ENCRYPT_BLOCK_ZERO_READY = aead_noise_block_zero ~key_ready:true false;;
let CANDIDATE_SNOW_DECRYPT_BLOCK_ZERO_READY = aead_noise_block_zero ~key_ready:true true;;

let snow_poly_pad_words = new_definition
 `snow_poly_pad_words (pad:int128) =
    (word_subword pad (0,32):int32,word_subword pad (32,32):int32,
     word_subword pad (64,32):int32,word_subword pad (96,32):int32)`;;

let SNOW_POLY_KEY_IMAGE = AEAD_FINAL_CODE_IMAGE `candidate_poly_key_mc:byte list` CANDIDATE_POLY_KEY_EXEC;;

let snow_poly_init_call decrypt =
  let mc,exec,fixed,size,start,off = if decrypt
    then `aead_noise_decrypt_mc:byte list`,AEAD_NOISE_DECRYPT_EXEC,0xb41eac,1156,552,132
    else `aead_noise_encrypt_mc:byte list`,AEAD_NOISE_ENCRYPT_EXEC,0xb42330,1040,524,128 in
  let n=mk_small_numeral in
  let goal = vsubst[mc,`mc:byte list`;n fixed,`fixed:num`;n size,`size:num`;
    n start,`start:num`;n (start+12),`stop:num`;n off,`off:num`]
    `pc = fixed /\ ALLPAIRS nonoverlapping [(word_add sp (word off),56)]
        [(word pc,size);(word 0xb452e8,96)]
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) mc /\ read PC s = word(pc+start) /\
           aligned_bytes_loaded s (word 0xb452e8) candidate_poly_key_mc /\ read SP s = sp /\
           read X29 s = word_add sp (word 512) /\
           read (memory :> bytes128(word_add sp (word 464))) s = raw /\
           read (memory :> bytes128(word_add sp (word 480))) s = pad)
      (\s. read PC s = word(pc+stop) /\
           aead_poly_limbs (word_add sp (word off)) 16 s = poly1305_key_words raw /\
           aead_poly_limbs (word_add sp (word off)) 36 s =
              (word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32) /\
           aead_poly_pad (word_add sp (word off)) s = snow_poly_pad_words pad)
      (MAYCHANGE [PC;X0;X8;X9;X10;X11;X12;X13;X30] ,, MAYCHANGE [Q0] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word off),56)] ,, MAYCHANGE [events])` in
  let simp = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  GEN_ALL(REWRITE_RULE[] (SPEC (n fixed) (GEN `pc:num` (prove(goal,
    REWRITE_TAC[ALLPAIRS;ALL;SNOW_POLY_KEY_IMAGE] THEN
    DISCH_THEN(fun p -> let fix=CONJUNCT1 p in STRIP_ASSUME_TAC(CONJUNCT2 p) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC exec (1--3) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `read PC s3`
      then ASSUME_TAC(CONV_RULE (RAND_CONV(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)) (REWRITE_RULE[fix] th))
      else failwith "Poly1305 BL target") THEN
    MP_TAC(SPECL [`0xb452e8`;`word_add sp (word 464):int64`;vsubst[n off,`off:num`] `word_add sp (word off):int64`;
                  vsubst[n(start+12),`stop:num`] `word(pc+stop):int64`;`raw:int128`;`pad:int128`] CANDIDATE_POLY1305_KEY) THEN
    ASM_REWRITE_TAC([SNOW_POLY_KEY_IMAGE;AEAD_READ_16_WORD] @ simp) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ARM_BIGSTEP_TAC exec "s4" THEN TRY (ASM_REWRITE_TAC[] THEN REWRITE_TAC[fix] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN NO_TAC) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) =
        vsubst[n off,`off:num`] `read (memory :> bytes128(word_add sp (word off))) s4` then
      STRIP_ASSUME_TAC(CONV_RULE(READ_MEMORY_SPLIT_CONV 2 THENC
        REWRITE_CONV simp THENC NUM_REDUCE_CONV THENC DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) th)
      else failwith "pad words") THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC([aead_poly_limbs;aead_poly_pad;snow_poly_pad_words;
        poly1305_key_words;LET_DEF;LET_END_DEF;PAIR_EQ] @ simp) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]))))));;

let CANDIDATE_SNOW_ENCRYPT_POLY_INIT = snow_poly_init_call false;;
let CANDIDATE_SNOW_DECRYPT_POLY_INIT = snow_poly_init_call true;;
