(* The empty-payload Noise transcript consists of the two handshake-hash
   blocks followed by its length block. The final comparison either reaches
   the zero-length payload call or returns the authentication error after
   wiping the ChaCha stream state, buffer and cursor. *)
let aead_noise_empty_tag = new_definition
 `aead_noise_empty_tag r h lo hi pad = poly1305_pad_add (poly1305_finish_words
   (poly1305_block r (aead_noise_ad_blocks r h lo hi)
     (word_join (word 0:int64) (word 32:int64)))) pad`;;

let CANDIDATE_AEAD_NOISE_AUTHENTICATE =
  let tagvalue = `aead_noise_empty_tag (r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)
                     (h0:int32,h1:int32,h2:int32,h3:int32,h4:int32) lo hi (p:int32,q:int32,u:int32,t:int32)` in
  let actual = `word_add sp (word 64):int64` in
  let source = INST [`0xb446c0`,`pc:num`] (SPEC_ALL CANDIDATE_AEAD_NOISE_COMPUTED_TAG_SAVED_LR) in
  let accept = SPECL [`0xb446c0`;`sp:int64`;actual;`tag:int64`;tagvalue;`expected:int128`;
                      `obj:int64`;`dst:int64`;`word 0:int64`] CANDIDATE_AEAD_VERIFY_AND_ROUTE in
  let reject = SPECL [`sp:int64`;actual;`tag:int64`;tagvalue;`expected:int128`;`obj:int64`;
                      `dst:int64`;`word 0:int64`;`0`;`lr:int64`] CANDIDATE_AEAD_REJECTED_PAYLOAD in
  let images = [AEAD_COMPARE_BYTE_IMAGE;AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC] in
  let rules = images @ [ALL;ALLPAIRS;SOME_FLAGS;C_ARGUMENTS;VAL_WORD_0;READ_MEMORY_BYTES_TRIVIAL;
    WORD_RULE `word_add (word_add sp (word 64)) (word 16):int64 = word_add sp (word 80)`] in
  let normalize th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th) in
  let call name th = MP_TAC(normalize th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
     ((MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC AEAD_DETACHED_DECRYPT_EXEC name THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  prove
  (`!sp obj ad dst tag lo hi expected r0 r1 r2 r3 r4 h0 h1 h2 h3 h4 p q u t lr cursor.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,176);(word_sub sp (word 80),80)]
      [(word 0xb446c0,964);(word 0xb45060,292);(word 0xb451bc,8);(word 0xb45184,56);
       (word 0xb451c4,292);(word 0xb46528,20);(word 0xb43d40,264);(obj,185);(ad,32);(tag,16)] /\
    ALLPAIRS nonoverlapping [(obj,185)]
      [(word 0xb446c0,964);(word 0xb45060,292);(word 0xb451bc,8);(word 0xb45184,56);
       (word 0xb451c4,292);(word 0xb46528,20);(word 0xb43d40,264);(ad,32);(tag,16)]
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0xb446c0) aead_detached_decrypt_mc /\ read PC s = word 0xb446c0 /\
           aligned_bytes_loaded s (word 0xb45060) candidate_poly_block_mc /\
           aligned_bytes_loaded s (word 0xb451bc) poly_proc_mc /\
           aligned_bytes_loaded s (word 0xb45184) aead_poly_finalize_mc /\
           aligned_bytes_loaded s (word 0xb451c4) candidate_poly_final_mc /\
           aligned_bytes_loaded s (word 0xb46528) aead_black_box_mc /\
           aligned_bytes_loaded s (word 0xb43d40) aead_stream_drop_mc /\
           read SP s = word_add sp (word 176) /\ read X0 s = obj /\ read X1 s = ad /\ read X2 s = word 32 /\
           read X3 s = dst /\ read X4 s = word 0 /\ read X5 s = tag /\ read X30 s = lr /\
           read (memory :> bytes8(word_add obj (word 184))) s = cursor /\
           read (memory :> bytes128 ad) s = lo /\ read (memory :> bytes128(word_add ad (word 16))) s = hi /\
           read (memory :> bytes128 tag) s = expected /\ aead_poly_pad obj s = (p,q,u,t) /\
           aead_poly_limbs obj 16 s = (r0,r1,r2,r3,r4) /\ aead_poly_limbs obj 36 s = (h0,h1,h2,h3,h4))
      (\s. if aead_noise_empty_tag (r0,r1,r2,r3,r4) (h0,h1,h2,h3,h4) lo hi (p,q,u,t) = expected then
              read PC s = word 0xb44cd4 /\ read SP s = sp /\ read X19 s = obj /\
              read X22 s = word 0 /\ read X30 s = word 0xb44a18 /\
              read (memory :> bytes64(word_add sp (word 88))) s = lr /\
              read (memory :> bytes8(word_add obj (word 184))) s = cursor /\
              C_ARGUMENTS [word_add obj (word 56);dst;word 0] s
           else read PC s = lr /\ read SP s = word_add sp (word 176) /\ read X0 s = word 1 /\
              read (memory :> bytes512(word_add obj (word 56))) s = word 0 /\
              read (memory :> bytes512(word_add obj (word 120))) s = word 0 /\
              read (memory :> bytes8(word_add obj (word 184))) s = word 0)
      (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                  X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
       MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(sp,176);memory :> bytes(word_sub sp (word 80),80);
                  memory :> bytes(word_add obj (word 36),20);memory :> bytes(word_add obj (word 56),129);
                  memory :> bytes(word_add (word_sub sp (word 16)) (word 12),1)] ,,
       MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC rules THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  call "s1" (REWRITE_RULE[GSYM aead_noise_empty_tag] source) THEN
  ASM_CASES_TAC (mk_eq(tagvalue,`expected:int128`)) THENL
   [call "s2" accept;call "s2" reject] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
