(* Consuming the last k bytes of an existing cache leaves the unread buffer
   and ChaCha core intact for the native full-block descriptor at +392. *)
let CANDIDATE_CHACHA20_STREAM_EXHAUST_CACHE = prove
 (`!k n pc sp core dst c ctr lr plain key state rest.
    0<k /\ k<64 /\ k<=n /\ n<2 EXP 63 /\ val(c:byte)+k=64 /\
    (n-k+63) DIV 64 <= 2 EXP 32-1-val(ctr:int32) /\ aligned 16 sp /\
    ALLPAIRS nonoverlapping [(sp,96)] [(word pc,908);(core,129);(dst,k);(word_add dst (word k),n-k)] /\
    ALLPAIRS nonoverlapping [(dst,k)] [(word pc,908);(core,129);(word_add dst (word k),n-k)]
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) stream_tail_apply_mc /\ read PC s=word pc /\
          read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word n /\ read X30 s=lr /\
          read (memory :> bytes32(word_add core (word 48))) s=ctr /\ read (memory :> bytes8(word_add core (word 128))) s=c /\
          read (memory :> bytes(core,64)) s=state /\ read (memory :> bytes(word_add dst (word k),n-k)) s=rest /\
          chacha20_stream_bytes dst k plain s /\ chacha20_stream_bytes (word_add core (word(128-k))) k key s)
     (\s. read PC s=word(pc+392) /\ read SP s=sp /\ read X19 s=core /\ read X20 s=word_add dst (word k) /\
          read X21 s=word(n-k) /\ read (memory :> bytes64(word_add sp (word 40))) s=lr /\
          read (memory :> bytes(core,64)) s=state /\ read (memory :> bytes(word_add dst (word k),n-k)) s=rest /\
          chacha20_stream_bytes dst k (\j. word_xor (plain j) (key j)) s)
     (MAYCHANGE [PC;SP;X8;X9;X10;X11;X12;X13;X14;X15;X19;X20;X21;X29] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,96);memory :> bytes(dst,k)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `word_zx(c:byte):int64 = word(64-k) /\ val c<64 /\ 0<val c /\ 64-val c=k` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[word_zx] THEN REPEAT CONJ_TAC THEN TRY AP_TERM_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int64)=n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[CHACHA20_CACHED_BYTE_IMAGE] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPEC_ALL CANDIDATE_CHACHA20_STREAM_CACHE_ENTRY_BOUNDED) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC STREAM_TAIL_APPLY_EXEC "s1" THEN
  TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`;`core:int64`;`dst:int64`;`word n:int64`;`plain:num->byte`;`key:num->byte`]
    (MP (MP (SPEC `k:num` CANDIDATE_CHACHA20_CACHED_TO_BULK) (ASSUME `k<64`)) (ASSUME `0<k`))) THEN
  ASM_SIMP_TAC[CHACHA20_CACHED_BYTE_IMAGE;SOME_FLAGS] THEN ARM_BIGSTEP_TAC STREAM_TAIL_APPLY_EXEC "s2" THEN
  TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WORD_SUB]);;

(* Follow the exhausted-cache path through the real BL, preserving the
   pending input and the already-XORed prefix while recording the descriptor. *)
let CANDIDATE_CHACHA20_CACHED_BULK_CALL =
  let original = SPEC_ALL CANDIDATE_CHACHA20_STREAM_EXHAUST_CACHE in
  let guard,run = dest_imp(concl original) in
  let head,args = strip_comb run in
  let pre = el 1 args and post = el 2 args and frame = el 3 args in
  let s,old = dest_abs post in
  let arguments = `read PC s = word 0xb44358 /\ read X0 s = core /\ read X1 s = word_add sp (word 8) /\
      read X22 s = word((n-k) MOD 64) /\ read X30 s = word(pc+420) /\
      read (memory :> bytes64(word_add sp (word 8))) s = word_add dst (word k) /\
      read (memory :> bytes64(word_add sp (word 16))) s = word_add dst (word k) /\
      read (memory :> bytes64(word_add sp (word 24))) s = word((n-k) DIV 64)` in
  let newpost = mk_abs(s,mk_conj(arguments,snd(dest_conj old))) in
  let newframe = vsubst[frame,`action:armstate->armstate->bool`] `(action:armstate->armstate->bool) ,, MAYCHANGE [X0;X1;X22;X30]` in
  GEN_ALL(prove(mk_imp(mk_conj(`pc=0xb44cd4`,guard),list_mk_comb(head,[hd args;pre;newpost;newframe])),
   REWRITE_TAC[ALL;ALLPAIRS;SOME_FLAGS] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "linked_pc") (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
   REMOVE_THEN "linked_pc" (fun fixed ->
   SUBGOAL_THEN `n-k<2 EXP 63` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
   MP_TAC(SPEC `n-k` CHACHA20_STREAM_LENGTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   ASM_SIMP_TAC[CHACHA20_CACHED_BYTE_IMAGE] THEN ENSURES_INIT_TAC "s0" THEN
   MP_TAC(REWRITE_RULE[ALL;ALLPAIRS;SOME_FLAGS] original) THEN
   ASM_SIMP_TAC[CHACHA20_CACHED_BYTE_IMAGE] THEN ARM_BIGSTEP_TAC STREAM_TAIL_APPLY_EXEC "s1" THEN
   TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN ARM_STEPS_TAC STREAM_TAIL_APPLY_EXEC (2--8) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[fixed] THEN
   CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV))));;
