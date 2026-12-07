(* Combine all sixteen native comparisons with the branch that controls
   access to payload decryption. The success target is the real XOR routine.
   Rejection reaches the cleanup label with the payload still untouched. *)
let CANDIDATE_AEAD_VERIFY_AND_ROUTE = prove
 (`!pc sp actual tag a b ctx dst len.
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(word_add (word_sub sp (word 16)) (word 12),1)]
       [(word pc,964);(word(pc+7784),20);(actual,16);(tag,16)]
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s = word(pc+420) /\
           aligned_bytes_loaded s (word(pc+7784)) aead_black_box_mc /\ read SP s = sp /\
           read X29 s = word_add actual (word 16) /\ read X22 s = tag /\
           read X19 s = ctx /\ read X21 s = dst /\ read X20 s = len /\
           read (memory :> bytes128 actual) s = a /\ read (memory :> bytes128 tag) s = b)
      (\s. read SP s = sp /\ read X19 s = ctx /\
           (if a = b then
              read PC s = word(pc+1556) /\ read X30 s = word(pc+856) /\ read X22 s = word 0 /\
              C_ARGUMENTS [word_add ctx (word 56);dst;len] s
            else read PC s = word(pc+856) /\ read X22 s = word 1))
      (MAYCHANGE [PC;SP;X0;X1;X2;X8;X9;X10;X22;X23;X24;X30] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add (word_sub sp (word 16)) (word 12),1)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS;C_ARGUMENTS] THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc+828`
    `\s. read X0 s = word(bitval (a:int128 = b)) /\ read SP s = sp /\ read X19 s = ctx /\
         read X21 s = dst /\ read X20 s = len` THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL CANDIDATE_AEAD_TAG_MATCH) THEN ASM_REWRITE_TAC[ALLPAIRS;ALL;SOME_FLAGS];
    MP_TAC(SPECL [`pc:num`;`ctx:int64`;`dst:int64`;`len:int64`;`a:int128 = b`]
       CANDIDATE_AEAD_TAG_ROUTE) THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS]] THEN
  ARM_ENSURES_SUBLEMMA_TAC (CONJ (fst AEAD_DETACHED_DECRYPT_EXEC) TRUTH) "s0" "s1" THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `a:int128 = b` THEN ASM_REWRITE_TAC[]);;
