(* The deepest detached call uses 448 bytes below Snow's 608-byte frame.
   The Poly1305 object lives at offset 132 in the outer frame. *)
let snow_decrypt_images = new_definition
 `snow_decrypt_images s <=>
   aligned_bytes_loaded s (word 0xb41eac) aead_noise_decrypt_mc /\
   aligned_bytes_loaded s (word 0xb446c0) aead_detached_decrypt_mc /\
   aligned_bytes_loaded s (word 0xb45060) candidate_poly_block_mc /\ aligned_bytes_loaded s (word 0xb451bc) poly_proc_mc /\
   aligned_bytes_loaded s (word 0xb45184) aead_poly_finalize_mc /\ aligned_bytes_loaded s (word 0xb451c4) candidate_poly_final_mc /\
   aligned_bytes_loaded s (word 0xb46528) aead_black_box_mc /\ aligned_bytes_loaded s (word 0xb43d40) aead_stream_drop_mc /\
   aligned_bytes_loaded s (word 0xb44cd4) aead_stream_apply_mc /\ aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc`;;

let snow_decrypt_layout = new_definition
 `snow_decrypt_layout (stack:int64) ad cipher dst n result <=>
    aligned 16 stack /\
    ALLPAIRS nonoverlapping [(stack,1056);(result,16)]
     [(word 0xb41eac,1156);(word 0xb446c0,964);(word 0xb45060,292);(word 0xb451bc,8);(word 0xb45184,56);
      (word 0xb451c4,292);(word 0xb46528,20);(word 0xb43d40,264);(word 0xb44cd4,908);(word 0xb44358,872)] /\
    ALLPAIRS nonoverlapping [(stack,1056)] [(ad,32);(cipher,16);(dst,n);(result,16)] /\ nonoverlapping (result,16) (dst,n)`;;

let snow_decrypt_valid = new_definition
 `snow_decrypt_valid raw pad lo hi (expected:int128) <=>
    (poly1305_reference (val(poly1305_r raw)) [lo;hi;word_join (word 0:int64) (word 32:int64)] 0 +
     val(poly1305_pack pad)) MOD 2 EXP 128 = val expected`;;

let snow_decrypt_post stack result dst n before lr valid =
  vsubst [stack,`stack:int64`;result,`result:int64`;dst,`dst:int64`;n,`n:num`;before,`before:num`;lr,`lr:int64`;valid,`ok:bool`]
   `\s. read PC s = lr /\ read SP s = word_add stack (word 1056) /\ read (memory :> bytes(dst,n)) s = before /\
        (if ok then read (memory :> bytes8 result) s = word 0 /\ read (memory :> bytes64(word_add result (word 8))) s = word 0
         else read (memory :> bytes8 result) s = word 1 /\ read (memory :> bytes8(word_add result (word 1))) s = word 6)`;;

let CANDIDATE_SNOW_DECRYPT_FRESH_KEY_RETURN =
  let pc = `0xb41eac` and sp = `word_add stack (word 448):int64` and obj = `word_add stack (word 580):int64` in
  let valid = `snow_decrypt_valid raw (p:int32,q:int32,u:int32,t:int32) lo hi expected` in
  let start = SPECL [pc;sp;`ad:int64`;`cipher:int64`;`dst:int64`;`result:int64`] CANDIDATE_SNOW_DECRYPT_EMPTY_DISPATCH in
  let detached = INST [`word_add stack (word 272):int64`,`sp:int64`;obj,`obj:int64`;`cipher:int64`,`tag:int64`;
    `word 0xb421c0:int64`,`lr:int64`;`result:int64`,`saved19:int64`;`word 0:int64`,`saved20:int64`]
    (SPEC_ALL CANDIDATE_SNOW_DECRYPT_DETACHED_FRESH_KEY) in
  let finish = SPECL [pc;sp;`result:int64`;`lr:int64`;valid;`dst:int64`;`n:num`;`before:num`] CANDIDATE_SNOW_DECRYPT_EMPTY_RESULT in
  let regs = `MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                   X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
              MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
              MAYCHANGE [memory :> bytes(stack,1056);memory :> bytes(result,16)] ,, MAYCHANGE [events]` in
  let spec = snow_decrypt_post `stack:int64` `result:int64` `dst:int64` `n:num` `before:num` `lr:int64` valid in
  let rules = [snow_decrypt_layout;snow_decrypt_images;snow_decrypt_valid;ALLPAIRS;ALL;SOME_FLAGS;C_ARGUMENTS;
    aead_poly_limbs;PAIR_EQ;aead_poly_pad;AEAD_FINAL_WRAPPER_IMAGE;AEAD_FINAL_BACKEND_IMAGE;AEAD_PROC_IMAGE;AEAD_POLY_BLOCK_IMAGE;
    AEAD_COMPARE_BYTE_IMAGE;AEAD_STREAM_BULK_IMAGE;
    AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_detached_decrypt_mc:byte list` AEAD_DETACHED_DECRYPT_EXEC;
    WORD_RULE `word_sub (word_add stack (word 272)) (word 80):int64 = word_add stack (word 192)`;
    WORD_RULE `word_sub (word_add stack (word 272)) (word 96):int64 = word_add stack (word 176)`;
    WORD_RULE `word_sub (word_add stack (word 272)) (word 272):int64 = stack`;
    WORD_RULE `word_add (word_sub (word_add stack (word 272)) (word 16)) (word 12):int64 = word_add stack (word 268)`;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let apply name th = MP_TAC(CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ARM_BIGSTEP_TAC AEAD_NOISE_DECRYPT_EXEC name THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(vsubst[spec,`post:armstate->bool`;regs,`frame:armstate->armstate->bool`]
  `snow_decrypt_layout stack ad cipher dst n result ==> ensures arm
     (\s. snow_decrypt_images s /\ read PC s = word 0xb420e0 /\ read SP s = word_add stack (word 448) /\
          read X29 s = word_add stack (word 960) /\ read X19 s = result /\ read X20 s = word 0 /\ read X21 s = dst /\
          read X22 s = word 32 /\ read X23 s = cipher /\ read X24 s = ad /\ read X27 s = word_add stack (word 580) /\
          read X28 s = word_add stack (word 768) /\ read (memory :> bytes64(word_add stack (word 968))) s = lr /\
          read (memory :> bytes(dst,n)) s = before /\ read (memory :> bytes128 ad) s = lo /\
          read (memory :> bytes128(word_add ad (word 16))) s = hi /\ read (memory :> bytes128 cipher) s = expected /\
          aead_poly_pad (word_add stack (word 580)) s = (p,q,u,t) /\
          aead_poly_limbs (word_add stack (word 580)) 16 s = poly1305_key_words raw /\
          aead_poly_limbs (word_add stack (word 580)) 36 s = (word 0,word 0,word 0,word 0,word 0))
     post frame`,
   REWRITE_TAC rules THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   apply "s1" start THEN apply "s2" detached THEN apply "s3" finish THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;
