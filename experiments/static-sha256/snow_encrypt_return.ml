(* After Poly1305 KeyInit returns, Snow erases its temporary 32-byte key,
   copies the stream state and calls detached encryption with an empty payload. *)
let CANDIDATE_SNOW_ENCRYPT_EMPTY_DISPATCH = prove
 (`!pc sp ad dst. aligned 16 sp /\ nonoverlapping (sp,512) (word pc,1040) ==>
   ensures arm
    (\s. aligned_bytes_loaded s (word pc) aead_noise_encrypt_mc /\ read PC s = word(pc+536) /\
         read SP s = sp /\ read X29 s = word_add sp (word 512) /\ read X19 s = word 0 /\
         read X20 s = dst /\ read X22 s = word 32 /\ read X23 s = ad /\ read X26 s = word_add sp (word 128))
    (\s. read PC s = word(pc+10068) /\ read X30 s = word(pc+760) /\ read SP s = sp /\
         C_ARGUMENTS [word_add sp (word 128);ad;word 32;dst;word 0] s /\ read X8 s = word_add sp (word 320) /\
         read (memory :> bytes8(word_add sp (word 312))) s = word 0 /\
         read (memory :> bytes256(word_add sp (word 464))) s = word 0)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(word_add sp (word 184),132);memory :> bytes(word_add sp (word 368),4);
                memory :> bytes(word_add sp (word 448),1);memory :> bytes(word_add sp (word 464),32)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC AEAD_NOISE_ENCRYPT_EXEC (1--42) THEN
  ABBREV_TAC `a = read(memory :> bytes8(word_add sp (word 449))) s42` THEN
  ABBREV_TAC `b = read(memory :> bytes8(word_add sp (word 450))) s42` THEN
  ABBREV_TAC `c = read(memory :> bytes8(word_add sp (word 451))) s42` THEN
  MP_TAC(READ_MEMORY_MERGE_CONV 2 `read(memory :> bytes32(word_add sp (word 448))) s42`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ARM_STEPS_TAC AEAD_NOISE_ENCRYPT_EXEC (43--47) THEN
  MEMORY_SPLIT_TAC 3 THEN MEMORY_SPLIT_TAC 4 THEN
  ARM_STEPS_TAC AEAD_NOISE_ENCRYPT_EXEC (48--56) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
  CONJ_TAC THENL [CONV_TAC WORD_BLAST; CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN
    CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]]);;

(* The zero status takes the successful branch. Snow reads the tag at result+1,
   cleans its temporary words and returns 16 after copying the tag to dst. *)
let CANDIDATE_SNOW_ENCRYPT_EMPTY_RESULT =
  let epi = SPECL [`pc:num`;`sp:int64`;`dst:int64`;`word 0:int64`;`tag:int128`;`lr:int64`]
                  CANDIDATE_AEAD_NOISE_ENCRYPT_TAG_RETURN in
  prove
   (`!pc sp dst cap tag lr. aligned 16 sp /\ 16 <= val(cap:int64) /\
      nonoverlapping (sp,608) (word pc,1040) /\
      nonoverlapping (dst,16) (word pc,1040) /\ nonoverlapping (dst,16) (sp,608)
      ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_noise_encrypt_mc /\ read PC s = word(pc+760) /\
           read SP s = sp /\ read X29 s = word_add sp (word 512) /\ read X26 s = word_add sp (word 128) /\
           read X19 s = word 0 /\ read X20 s = dst /\ read X21 s = cap /\
           read (memory :> bytes8(word_add sp (word 320))) s = word 0 /\
           read (memory :> bytes128(word_add sp (word 321))) s = tag /\
           read (memory :> bytes64(word_add sp (word 520))) s = lr)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 608) /\ read X0 s = word 16 /\
           read (memory :> bytes128 dst) s = tag)
      (MAYCHANGE [PC;SP;X0;X8;X19;X20;X21;X22;X23;X24;X25;X26;X28;X29;X30] ,,
       MAYCHANGE [Q0] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(sp,144);memory :> bytes(dst,16)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `15 <= val(cap:int64) /\ ~(val(word_sub cap (word 15)) = 0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_EQ_0; GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ARM_STEPS_TAC AEAD_NOISE_ENCRYPT_EXEC (1--38) THEN
    MP_TAC(REWRITE_RULE[WORD_ADD_0;SOME_FLAGS] epi) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ARM_BIGSTEP_TAC AEAD_NOISE_ENCRYPT_EXEC "s39" THEN
    TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let snow_encrypt_return_code = new_definition
 `snow_encrypt_return_code s <=>
    aligned_bytes_loaded s (word 0xb42330) aead_noise_encrypt_mc /\
    aligned_bytes_loaded s (word 0xb44a84) aead_detached_encrypt_mc /\
    aligned_bytes_loaded s (word 0xb45060) candidate_poly_block_mc /\
    aligned_bytes_loaded s (word 0xb451bc) poly_proc_mc /\
    aligned_bytes_loaded s (word 0xb45184) aead_poly_finalize_mc /\
    aligned_bytes_loaded s (word 0xb451c4) candidate_poly_final_mc /\
    aligned_bytes_loaded s (word 0xb44cd4) aead_stream_apply_mc /\
    aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\
    aligned_bytes_loaded s (word 0xb43d40) aead_stream_drop_mc`;;

let snow_encrypt_return_layout = new_definition
 `snow_encrypt_return_layout sp ad dst <=>
   aligned 16 sp /\
   ALLPAIRS nonoverlapping [(word_sub sp (word 432),432);(sp,608);(dst,16)]
    [(word 0xb42330,1040);(word 0xb44a84,572);(word 0xb45060,292);(word 0xb451bc,8);
     (word 0xb45184,56);(word 0xb451c4,292);(word 0xb44cd4,908);(word 0xb44358,872);(word 0xb43d40,264)] /\
   ALLPAIRS nonoverlapping [(word_sub sp (word 432),432);(sp,608)] [(ad,32)] /\
   nonoverlapping (dst,16) (sp,608)`;;

let snow_encrypt_post_key_via decorate return_th saved =
  let pc = `0xb42330` and obj = `word_add sp (word 128):int64` and result = `word_add sp (word 320):int64` in
  let r = `poly1305_key_words raw` and p = `snow_poly_pad_words pad` in
  let zero = `(word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32)` in
  let tag = list_mk_comb(`aead_noise_empty_tag`,[r;zero;`lo:int128`;`hi:int128`;p]) in
  let rpair = aead_encrypt_expand r and ppair = aead_encrypt_expand p in
  let fields tm names = zip (striplist dest_pair tm) (map (fun n -> mk_var(n,`:int32`)) names) in
  let call = INST (
    [`word_sub sp (word 432):int64`,`stack:int64`;obj,`obj:int64`;result,`result:int64`;
     `word 0xb42628:int64`,`lr:int64`;`word 0:int64`,`saved19:int64`;`dst:int64`,`saved20:int64`;
     `cap:int64`,`saved21:int64`;obj,`saved26:int64`;`word_add sp (word 512):int64`,`saved29:int64`] @
    fields (rhs(concl rpair)) ["r0";"r1";"r2";"r3";"r4"] @ fields zero ["h0";"h1";"h2";"h3";"h4"] @
    fields (rhs(concl ppair)) ["p";"q";"u";"t"])
    (SPEC_ALL CANDIDATE_SNOW_ENCRYPT_DETACHED_RETURN) in
  let call = REWRITE_RULE[GSYM rpair;GSYM ppair;GSYM aead_noise_empty_tag] call in
  let finish = SPECL ([pc;`sp:int64`;`dst:int64`;`cap:int64`;tag;`lr:int64`] @ saved) return_th in
  let rules = [snow_encrypt_return_layout;snow_encrypt_return_code;ALLPAIRS;ALL;SOME_FLAGS;C_ARGUMENTS;
    aead_poly_limbs;aead_poly_pad;poly1305_key_words;snow_poly_pad_words;LET_DEF;LET_END_DEF;PAIR_EQ;
    AEAD_FINAL_CODE_IMAGE `aead_detached_encrypt_mc:byte list` AEAD_DETACHED_ENCRYPT_EXEC;
    AEAD_FINAL_WRAPPER_IMAGE;AEAD_FINAL_BACKEND_IMAGE;AEAD_PROC_IMAGE;AEAD_POLY_BLOCK_IMAGE;
    AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;AEAD_STREAM_BULK_IMAGE;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_RULE `word_add (word_sub a (word 432)) (word 432):int64 = a` ] in
  let norm th = REWRITE_RULE[WORD_RULE `word_add (word_sub a (word 432)) (word 432):int64 = a`]
    (CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th)) in
  let apply name th = MP_TAC(norm th) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ARM_BIGSTEP_TAC AEAD_NOISE_ENCRYPT_EXEC name THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  prove
   (decorate `!sp ad dst cap raw pad lo hi lr. snow_encrypt_return_layout sp ad dst /\ 16 <= val(cap:int64)
     ==> ensures arm
      (\s. snow_encrypt_return_code s /\ read PC s = word(0xb42330+536) /\ read SP s = sp /\
           read X29 s = word_add sp (word 512) /\ read X19 s = word 0 /\ read X20 s = dst /\
           read X21 s = cap /\ read X22 s = word 32 /\ read X23 s = ad /\ read X26 s = word_add sp (word 128) /\
           read (memory :> bytes64(word_add sp (word 520))) s = lr /\
           read (memory :> bytes128 ad) s = lo /\ read (memory :> bytes128(word_add ad (word 16))) s = hi /\
           aead_poly_limbs (word_add sp (word 128)) 16 s = poly1305_key_words raw /\
           aead_poly_limbs (word_add sp (word 128)) 36 s =
                 (word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32) /\
           aead_poly_pad (word_add sp (word 128)) s = snow_poly_pad_words pad)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 608) /\ read X0 s = word 16 /\
           read (memory :> bytes128 dst) s =
             aead_noise_empty_tag (poly1305_key_words raw)
               (word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32) lo hi (snow_poly_pad_words pad))
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                  X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 432),432);memory :> bytes(sp,512);memory :> bytes(dst,16)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN apply "s1" (SPECL [pc;`sp:int64`;`ad:int64`;`dst:int64`] CANDIDATE_SNOW_ENCRYPT_EMPTY_DISPATCH) THEN
    apply "s2" call THEN apply "s3" finish THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC);;

let snow_encrypt_post_key_with decorate = snow_encrypt_post_key_via decorate CANDIDATE_SNOW_ENCRYPT_EMPTY_RESULT [];;

let CANDIDATE_SNOW_ENCRYPT_POST_KEY_RETURN = snow_encrypt_post_key_with I;;
