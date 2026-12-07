(* Actual Primitives::open entry to Boolean return for the Noise second flight.
   The nested Snow call owns the 1,056 bytes directly below the adapter frame. *)
let client_open_regions = new_definition
 `client_open_regions:(int64#num)list =
    [(word 0x5137d0,248);(word 0x514518,12);(word 0x514534,1156);(word 0x516d58,964);
     (word 0x5179e0,292);(word 0x517b3c,8);(word 0x517b04,56);(word 0x517b44,292);
     (word 0x518ea8,20);(word 0x5163d8,264);(word 0x51736c,908);(word 0x5169f0,872);
     (word 0x5167b0,576);(word 0x517c68,96);(word 0x56c2f0,188);(word 0x201200,16);
     (word 0x5f0d50,56);(word 0x5f0d70,8);(word 0x5f0d80,8);(word 0x22e340,32)]`;;

let CANDIDATE_CLIENT_OPEN_SECOND_FLIGHT =
 let at n=vsubst[mk_small_numeral n,`n:num`] `word_add stack(word n):int64` in
 let loc=at 1056 and ok=`snow_handshake_tag k (word 0) lo hi=(expected:int128)` in
 let entry=INST[loc,`sp:int64`] (SPEC_ALL CANDIDATE_CLIENT_OPEN_INSTALL_AND_DISPATCH) in
 let live n=match n with 19 -> `word 16:int64` | 25 -> `obj:int64` | 28 -> `word 0x514518:int64` | 29 -> at 1088
   | _ -> list_mk_icomb "read"[mk_const("X"^string_of_int n,[]);`s1:armstate`] in
 let saved=map(fun n -> live n,mk_var("savedX"^string_of_int n,`:int64`))(19--29) in
 let cipher=INST (saved @ [`obj:int64`,`key:int64`;loc,`result:int64`;`tag:int64`,`cipher:int64`;`word 0:int64`,`nonce:int64`;
    `word 0:int64`,`cap:int64`;`0`,`before:num`;`word 0x513848:int64`,`lr:int64`])
    (SPEC_ALL CLIENT_SNOW_DECRYPT_ABI_MATCH) in
 let finish=INST[loc,`sp:int64`;ok,`ok:bool`] (SPEC_ALL CANDIDATE_CLIENT_OPEN_RETIRE_AND_VERDICT) in
 let empty=prove(`!p s. read(memory :> bytes(p,0)) s=0`,REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL]) in
 let rules=[client_open_regions;client_open_images;client_snow_decrypt_images;client_snow_decrypt_layout;empty;
   ALLPAIRS;ALL;APPEND;C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;SOME_FLAGS;VAL_WORD_0;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] @
   map fst [CLIENT_NOISE_OPEN_EXEC;CLIENT_SNOW_DECRYPT_EXEC;CLIENT_SNOW_CIPHER_SET_EXEC;CLIENT_AEAD_DETACHED_DECRYPT_EXEC;
    CANDIDATE_POLY_BLOCK_EXEC;POLY_PROC_EXEC;AEAD_POLY_FINALIZE_EXEC;CANDIDATE_POLY_FINAL_EXEC;CLIENT_AEAD_BLACK_BOX_EXEC;
    AEAD_STREAM_DROP_EXEC;CLIENT_AEAD_STREAM_START_EXEC;CANDIDATE_CHACHA_BULK_OUTPUT_EXEC;CANDIDATE_CHACHA_SAVE_EXEC;
    CANDIDATE_POLY_KEY_EXEC;CANDIDATE_MEMCPY_EXEC] in
 let call n t=let h=REWRITE_RULE rules(CONV_RULE client_seal_red(REWRITE_RULE rules t)) in MP_TAC h THEN
   ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE (SIMP_TAC[NONOVERLAPPING_TRIVIAL] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ARM_BIGSTEP_TAC CLIENT_NOISE_OPEN_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
 GEN_ALL(prove(vsubst [ok,`ok:bool`]
  `aligned 16 stack /\ nonoverlapping(stack,1184)(obj,32) /\
    ALLPAIRS nonoverlapping [(stack,1184);(obj,32)]
      (APPEND client_open_regions [(receiver,64);(key,32);(ad,32);(tag,16)])
    ==> ensures arm
     (\s. client_open_images s /\ client_snow_decrypt_images s /\
          aligned_bytes_loaded s (word 0x5167b0) candidate_chacha_block_mc /\
          aligned_bytes_loaded s (word 0x517c68) candidate_poly_key_mc /\
          aligned_bytes_loaded s (word 0x56c2f0) candidate_memcpy_mc /\
          read(memory :> bytes128(word 0x201200)) s=word 0x6b20657479622d323320646e61707865 /\
          read PC s=word 0x5137d0 /\ read SP s=word_add stack(word 1184) /\ read X30 s=lr /\
          C_ARGUMENTS [receiver;key;word 0;ad;word 32;tag;word 16;dst] s /\
          read(memory :> bytes64(word_add stack(word 1184))) s=word 0 /\
          read(memory :> bytes64(word_add receiver(word 48))) s=obj /\
          read(memory :> bytes64(word_add receiver(word 56))) s=word 0x5f0d50 /\
          read(memory :> bytes256 key) s=k /\ read(memory :> bytes128 ad) s=lo /\
          read(memory :> bytes128(word_add ad(word 16))) s=hi /\ read(memory :> bytes128 tag) s=expected)
     (\s. read PC s=lr /\ read SP s=word_add stack(word 1184) /\ read X0 s=word(bitval ok) /\ (ok ==> read X1 s=word 0) /\
          read(memory :> bytes256 obj) s=word 0)
     (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
                 X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
      MAYCHANGE [Q0;Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(stack,1184);memory :> bytes(obj,32)])`,
  REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x5137d0) client_noise_open_mc` ASSUME_TAC THENL
    [ASM_REWRITE_TAC rules THEN CONV_TAC client_seal_red THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  call "s1" entry THEN call "s2" cipher THEN call "s3" finish THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
