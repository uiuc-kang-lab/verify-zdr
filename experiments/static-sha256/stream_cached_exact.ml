(* A request ending exactly on a saved block boundary runs the empty bulk
   backend, resets the cursor and returns without advancing the block counter. *)
let CANDIDATE_CHACHA20_STREAM_EXACT_CACHE =
 let same=TRANS stream_tail_apply_mc (SYM aead_stream_apply_mc) in
 let zero=prove(`!p s:armstate. read (memory :> bytes(p,0)) s=0`,
       REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL]) in
 let first=INST[`k:num`,`n:num`;`0`,`rest:num`;`read (memory :> bytes(core,64)) s0`,`state:num`]
     (SPEC_ALL CANDIDATE_CHACHA20_STREAM_EXHAUST_CACHE) in
 let dispatch=SPECL [`pc:num`;`sp:int64`;`core:int64`;`word_add dst (word k):int64`;`0`;`lr:int64`]
     CANDIDATE_CHACHA20_STREAM_DISPATCH_SHORT in
 let rules=[same;CHACHA20_STREAM_BULK_IMAGE;SOME_FLAGS;ALL;ALLPAIRS;zero;SUB_REFL;ARITH] in
 prove
 (`!k pc sp core dst c ctr lr plain key.
    pc=0xb44cd4 /\ 0<k /\ k<64 /\ val(c:byte)+k=64 /\ chacha20_stream_geometry pc sp core dst k ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) aead_stream_apply_mc /\ aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc /\
          read PC s=word pc /\ read SP s=word_add sp (word 96) /\ read X0 s=core /\ read X1 s=dst /\ read X2 s=word k /\ read X30 s=lr /\
          read (memory :> bytes32(word_add core (word 48))) s=ctr /\ read (memory :> bytes8(word_add core (word 128))) s=c /\
          chacha20_stream_bytes dst k plain s /\ chacha20_stream_bytes (word_add core (word(128-k))) k key s)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 96) /\
          read (memory :> bytes8(word_add core (word 128))) s=word 0 /\ read (memory :> bytes32(word_add core (word 48))) s=ctr /\
          chacha20_stream_bytes dst k (\j. word_xor (plain j) (key j)) s)
     (MAYCHANGE [PC;SP;X0;X1;X8;X9;X10;X11;X12;X13;X14;X15;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,96);memory :> bytes(dst,k);
       memory :> bytes(word_sub sp (word 176),176);memory :> bytes(word_add core (word 128),1)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC(chacha20_stream_geometry::rules) THEN DISCH_THEN(fun th->MAP_EVERY ASSUME_TAC(CONJUNCTS th)) THEN
  UNDISCH_THEN `pc=0xb44cd4` (fun linkpc ->
  ASM_SIMP_TAC[CHACHA20_CACHED_BYTE_IMAGE] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(REWRITE_RULE rules first) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_ARITH_TAC THEN NO_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
  ASM_SIMP_TAC[CHACHA20_CACHED_BYTE_IMAGE] THEN ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s1" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(REWRITE_RULE rules dispatch) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST[ACCEPT_TAC linkpc;FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
  ARM_BIGSTEP_TAC AEAD_STREAM_START_EXEC "s2" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ARM_STEPS_TAC AEAD_STREAM_EMPTY_CALL_EXEC [3] THEN ARM_STEPS_TAC AEAD_STREAM_RETURN_EXEC (4--10) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
