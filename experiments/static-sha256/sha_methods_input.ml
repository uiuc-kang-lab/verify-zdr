(* Paths for the two HMAC input calls. Reset starts with an empty buffer and
 * the 64-byte pad leaves it empty again before the payload reaches input. *)
let SHA_INPUT_PREFIX_EXEC = ARM_MK_EXEC_RULE sha_input_mc;;

let SHA_INPUT_EMPTY_LARGE_COMPRESS_CALL = prove
 (`!pc sp obj src len counter fp lr r22 r21 r20 r19.
    aligned 16 sp /\ 64 <= val len /\
    nonoverlapping (sp,48) (word pc,220) /\ nonoverlapping (sp,48) (obj,105) /\
    nonoverlapping (obj,105) (word pc,220)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_input_mc /\ read PC s = word pc /\
          read SP s = word_add sp (word 48) /\ C_ARGUMENTS [obj;src;len] s /\
          read X29 s = fp /\ read X30 s = lr /\ read X22 s = r22 /\ read X21 s = r21 /\
          read X20 s = r20 /\ read X19 s = r19 /\
          read (memory :> bytes8(word_add obj (word 104))) s = word 0 /\
          read (memory :> bytes64(word_add obj (word 32))) s = counter)
     (\s. read PC s = word(pc+20780) /\ read X30 s = word(pc+180) /\ read SP s = sp /\
          C_ARGUMENTS [obj;src;word_ushr len 6] s /\ read X19 s = obj /\
          read X20 s = word_and len (word 63) /\ read X21 s = src /\
          read X22 s = word_and len (word 0x7fffffffffffffc0) /\
          read (memory :> bytes64(word_add obj (word 32))) s = word_add counter (word_ushr len 6) /\
          read (memory :> bytes64 sp) s = fp /\
          read (memory :> bytes64(word_add sp (word 8))) s = lr /\
          read (memory :> bytes64(word_add sp (word 16))) s = r22 /\
          read (memory :> bytes64(word_add sp (word 24))) s = r21 /\
          read (memory :> bytes64(word_add sp (word 32))) s = r20 /\
          read (memory :> bytes64(word_add sp (word 40))) s = r19)
     (MAYCHANGE [PC; SP; X0; X2; X8; X9; X19; X20; X21; X22; X29; X30] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(obj,105); memory :> bytes(sp,48)] ,,
      MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(word_ushr (len:int64) 6) = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_USHR;ARITH;DIV_EQ_0] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_SIM_TAC SHA_INPUT_PREFIX_EXEC (1--23));;

let SHA_INPUT_AFTER_COMPRESS_EXEC =
  sha_method_slice "sha_input_after_compress" sha_input_mc 180 20;;

let SHA_INPUT_REMAINDER_MEMCPY_CALL = prove
 (`!pc sp obj src lo hi.
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) sha_input_after_compress /\ read PC s = word pc /\
          read SP s = sp /\ read X19 s = obj /\ read X20 s = lo /\
          read X21 s = src /\ read X22 s = hi)
     (\s. read PC s = word(pc+305692) /\ read X30 s = word(pc+20) /\ read SP s = sp /\
          C_ARGUMENTS [word_add obj (word 40);word_add src hi;lo] s)
     (MAYCHANGE [PC; X0; X1; X2; X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC SHA_INPUT_AFTER_COMPRESS_EXEC (1--5));;
