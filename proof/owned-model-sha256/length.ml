(* The suffix is one complete padding block for a 64-byte-aligned input.
   The store at +304 replaces precisely the last eight zero bytes. *)
let OWNED_DIGEST_ZERO_LENGTH = prove
 (`!pc sp len. aligned 16 sp /\ nonoverlapping(sp,352)(word pc,356) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) owned_digest_mc /\ read PC s=word(pc+240) /\
          read SP s=sp /\ read X20 s=word_add sp(word 152) /\ read X22 s=word 0 /\ read X21 s=len /\
          read(memory :> bytes8(word_add sp(word 152))) s=word 128 /\
          read(memory :> bytes(word_add sp(word 153),63)) s=0)
     (\s. read PC s=word(pc+260716) /\ read X30 s=word(pc+316) /\
          C_ARGUMENTS [word_add sp(word 112);word_add sp(word 152);word 1] s /\
          read(memory :> bytes(word_add sp(word 152),64)) s=128+2 EXP 448*val(len:int64))
     (MAYCHANGE [PC;X0;X1;X2;X8;X30] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(word_add sp(word 208),8)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`s0:armstate`;`word_add sp(word 153):int64`;`63`;`55`] SHA256_ZERO_BYTES_PREFIX) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  SUBGOAL_THEN `read(memory :> bytes(word_add sp(word 152),56)) s0=128` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `56=1+55`] THEN REWRITE_TAC[SHA256_READ_BYTES_JOIN;READ_MEMORY_BYTES_BYTES8;
     GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  ARM_STEPS_TAC OWNED_DIGEST_EXEC (1--8) THEN ENSURES_FINAL_STATE_TAC THEN
  ONCE_REWRITE_TAC[ARITH_RULE `64=56+8`] THEN
  ASM_REWRITE_TAC[SHA256_READ_BYTES_JOIN;SHA256_READ_NUM_8;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH]);;

let OWNED_DIGEST_ALIGNED_MESSAGE = prove
 (`!msg k. LENGTH msg = 64*k ==>
    sha256_message_state sha256_standard_iv msg =
      sha256_chain (sha256_words(sha256_chain sha256_standard_iv (num_of_bytelist msg) k))
        (128+2 EXP 448*val(word_bytereverse(word(512*k):int64))) 1`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`sha256_standard_iv`;`msg:byte list`;`[]:byte list`;`k:num`]
     SHA256_MESSAGE_PADDED_RESULT) THEN
  ASM_REWRITE_TAC[APPEND_NIL;LENGTH;num_of_bytelist;sha256_padded_result;ADD_CLAUSES;MULT_CLAUSES;ARITH;
    ARITH_RULE `8*(64*k)=512*k`]);;
