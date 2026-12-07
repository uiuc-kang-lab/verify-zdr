(* The authenticated-decryption failure path drops its stream-cipher state.
   The drop helper clears the keystream buffer and the buffered-byte cursor. *)
let aead_stream_drop_mc = define_assert_word_list "aead_stream_drop_mc"
  (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_AEAD_STREAM_DROP_BIN")))
  [
    0x3901001f; 0x3901041f; 0x3901081f; 0x39010c1f; 0x3901101f; 0x3901141f;
    0x3901181f; 0x39011c1f; 0x3901201f; 0x3901241f; 0x3901281f; 0x39012c1f;
    0x3901301f; 0x3901341f; 0x3901381f; 0x39013c1f; 0x3901401f; 0x3901441f;
    0x3901481f; 0x39014c1f; 0x3901501f; 0x3901541f; 0x3901581f; 0x39015c1f;
    0x3901601f; 0x3901641f; 0x3901681f; 0x39016c1f; 0x3901701f; 0x3901741f;
    0x3901781f; 0x39017c1f; 0x3901801f; 0x3901841f; 0x3901881f; 0x39018c1f;
    0x3901901f; 0x3901941f; 0x3901981f; 0x39019c1f; 0x3901a01f; 0x3901a41f;
    0x3901a81f; 0x3901ac1f; 0x3901b01f; 0x3901b41f; 0x3901b81f; 0x3901bc1f;
    0x3901c01f; 0x3901c41f; 0x3901c81f; 0x3901cc1f; 0x3901d01f; 0x3901d41f;
    0x3901d81f; 0x3901dc1f; 0x3901e01f; 0x3901e41f; 0x3901e81f; 0x3901ec1f;
    0x3901f01f; 0x3901f41f; 0x3901f81f; 0x3901fc1f; 0x3902001f; 0xd65f03c0;
  ];;
let AEAD_STREAM_DROP_EXEC = ARM_MK_EXEC_RULE aead_stream_drop_mc;;

let CANDIDATE_AEAD_DROP_KEYSTREAM = prove
 (`!pc p lr. nonoverlapping (word_add p (word 64),65) (word pc,264)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_stream_drop_mc /\ read PC s = word pc /\
           read X0 s = p /\ read X30 s = lr)
      (\s. read PC s = lr /\ read (memory :> bytes512(word_add p (word 64))) s = word 0 /\
           read (memory :> bytes8(word_add p (word 128))) s = word 0)
      (MAYCHANGE [PC] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add p (word 64),65)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC AEAD_STREAM_DROP_EXEC (1--66) THEN
  CONV_TAC (READ_MEMORY_SPLIT_CONV 6) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

let CANDIDATE_AEAD_STREAM_DROP_CALL = prove
 (`!pc ctx. ensures arm
       (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s = word(pc+856) /\
            read X19 s = ctx)
       (\s. read PC s = word(pc + (2 EXP 64 - 2432)) /\ read X30 s = word(pc+864) /\
            read X0 s = word_add ctx (word 56))
       (MAYCHANGE [PC;X0;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ARM_SIM_TAC AEAD_DETACHED_DECRYPT_EXEC (1--2) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CANDIDATE_AEAD_DETACHED_STATUS_RETURN = prove
 (`!pc sp ctx lr flag.
    aligned 16 sp /\ nonoverlapping (word_add ctx (word 56),64) (sp,176) /\
    nonoverlapping (word_add ctx (word 56),64) (word pc,964)
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s = word(pc+864) /\
            read SP s = sp /\ read X19 s = ctx /\ read X22 s = word_zx (flag:int32) /\
            read (memory :> bytes64(word_add sp (word 88))) s = lr)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 176) /\ read X0 s = word_zx flag /\
            read (memory :> bytes512(word_add ctx (word 56))) s = word 0)
       (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
        MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add ctx (word 56),64)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ARM_SIM_TAC AEAD_DETACHED_DECRYPT_EXEC (1--25) THEN
  REPEAT CONJ_TAC THEN (CONV_TAC WORD_BLAST ORELSE
  (CONV_TAC (READ_MEMORY_SPLIT_CONV 4) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN BITBLAST_TAC)));;

(* At rejection, the payload keystream call has been skipped. Carry the
   original payload value through the buffer destructor and state wipe. *)
let CANDIDATE_AEAD_REJECT_RETURN = prove
 (`!sp ctx buf n payload lr.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(word_add ctx (word 56),129)]
      [(word 0xb446c0,964);(word 0xb43d40,264);(sp,176);(buf,n)]
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word 0xb446c0) aead_detached_decrypt_mc /\ read PC s = word 0xb44a18 /\
            aligned_bytes_loaded s (word 0xb43d40) aead_stream_drop_mc /\
            read SP s = sp /\ read X19 s = ctx /\ read X22 s = word 1 /\
            read (memory :> bytes64(word_add sp (word 88))) s = lr /\
            read (memory :> bytes(buf,n)) s = payload)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 176) /\ read X0 s = word 1 /\
            read (memory :> bytes(buf,n)) s = payload /\
            read (memory :> bytes512(word_add ctx (word 56))) s = word 0 /\
            read (memory :> bytes512(word_add ctx (word 120))) s = word 0 /\
            read (memory :> bytes8(word_add ctx (word 184))) s = word 0)
       (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
        MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add ctx (word 56),129)])`,
  let common = `read SP s = sp /\ read X19 s = ctx /\ read X22 s = word 1 /\
                read (memory :> bytes64(word_add sp (word 88))) s = lr /\
                read (memory :> bytes(buf,n)) s = payload` in
  let mid t = mk_abs(`s:armstate`,mk_conj(common,t)) in
  let norm = CONV_RULE (DEPTH_CONV (NUM_ADD_CONV ORELSEC WORD_ADD_CONV)) o
             REWRITE_RULE[GSYM WORD_ADD_ASSOC] in
  let apply th =
    let th = CONV_RULE (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) (norm th) in
    MP_TAC th THEN
    (if is_imp(concl th) then ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);ALL_TAC] else ALL_TAC) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC (map (fun e -> CONJ (fst e) TRUTH)
      [AEAD_DETACHED_DECRYPT_EXEC;AEAD_STREAM_DROP_EXEC]) "s0" "s1" THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL] THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `0xb43d40` (mid
    `aligned_bytes_loaded s (word 0xb43d40) aead_stream_drop_mc /\
     read X0 s = word_add ctx (word 56) /\ read X30 s = word 0xb44a20`) THEN CONJ_TAC THENL
   [apply(SPECL [`0xb446c0`;`ctx:int64`] CANDIDATE_AEAD_STREAM_DROP_CALL);ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `0xb44a20` (mid
    `read (memory :> bytes512(word_add ctx (word 120))) s = word 0 /\
     read (memory :> bytes8(word_add ctx (word 184))) s = word 0`) THEN CONJ_TAC THENL
   [apply(SPECL [`0xb43d40`;`word_add ctx (word 56):int64`;`word 0xb44a20:int64`] CANDIDATE_AEAD_DROP_KEYSTREAM);
    apply(SPECL [`0xb446c0`;`sp:int64`;`ctx:int64`;`lr:int64`;`word 1:int32`] CANDIDATE_AEAD_DETACHED_STATUS_RETURN)]);;

(* From the first comparison to RET for any two distinct 128-bit tags, the
   payload retains every entry byte. The stream state, buffer and cursor are
   zero on return. The computed tag is the one left by the Poly1305 callee. *)
let CANDIDATE_AEAD_REJECTED_PAYLOAD = prove
 (`!sp actual tag a b ctx buf len payload lr.
    ~(a:int128 = b) /\ aligned 16 sp /\
    ALLPAIRS nonoverlapping [(word_add (word_sub sp (word 16)) (word 12),1)]
      [(word 0xb446c0,964);(word 0xb46528,20);(actual,16);(tag,16);
       (word 0xb43d40,264);(sp,176);(buf,val(len:int64))] /\
    ALLPAIRS nonoverlapping [(word_add ctx (word 56),129)]
      [(word 0xb446c0,964);(word 0xb43d40,264);(sp,176);(buf,val(len:int64))]
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word 0xb446c0) aead_detached_decrypt_mc /\ read PC s = word 0xb44864 /\
           aligned_bytes_loaded s (word 0xb46528) aead_black_box_mc /\
           aligned_bytes_loaded s (word 0xb43d40) aead_stream_drop_mc /\
           read SP s = sp /\ read X29 s = word_add actual (word 16) /\ read X22 s = tag /\
           read X19 s = ctx /\ read X21 s = buf /\ read X20 s = len /\
           read (memory :> bytes128 actual) s = a /\ read (memory :> bytes128 tag) s = b /\
           read (memory :> bytes64(word_add sp (word 88))) s = lr /\
           read (memory :> bytes(buf,val(len:int64))) s = payload)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 176) /\ read X0 s = word 1 /\
           read (memory :> bytes(buf,val(len:int64))) s = payload /\
           read (memory :> bytes512(word_add ctx (word 56))) s = word 0 /\
           read (memory :> bytes512(word_add ctx (word 120))) s = word 0 /\
           read (memory :> bytes8(word_add ctx (word 184))) s = word 0)
      (MAYCHANGE [PC;SP;X0;X1;X2;X8;X9;X10;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add (word_sub sp (word 16)) (word 12),1);
                  memory :> bytes(word_add ctx (word 56),129)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `0xb44a18`
    `\s. aligned_bytes_loaded s (word 0xb43d40) aead_stream_drop_mc /\ read SP s = sp /\
         read X19 s = ctx /\ read X22 s = word 1 /\
         read (memory :> bytes64(word_add sp (word 88))) s = lr /\
         read (memory :> bytes(buf,val(len:int64))) s = payload` THEN CONJ_TAC THENL
   [MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPECL [`0xb446c0`;`sp:int64`;`actual:int64`;`tag:int64`;
        `a:int128`;`b:int128`;`ctx:int64`;`buf:int64`;`len:int64`] CANDIDATE_AEAD_VERIFY_AND_ROUTE)) THEN
    ASM_REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC (map (fun e -> CONJ (fst e) TRUTH)
      [AEAD_DETACHED_DECRYPT_EXEC;AEAD_STREAM_DROP_EXEC]) "s0" "s1" THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`sp:int64`;`ctx:int64`;`buf:int64`;`val(len:int64)`;`payload:num`;`lr:int64`]
        CANDIDATE_AEAD_REJECT_RETURN) THEN ASM_REWRITE_TAC[ALLPAIRS;ALL] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC (rand(concl th)) THEN
      CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC th])]);;
