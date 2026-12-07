let CLIENT_NITRO_HASH_EXEC=ARM_MK_EXEC_RULE client_nitro_mc;;

let CLIENT_NITRO_HASH_METHOD_CALL = prove
 (`!pc sp out data n lr oldfp r19 r20 r21.
    pc=0x38f7fc /\ aligned 16 sp /\ nonoverlapping (sp,192) (word pc,212) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_nitro_mc /\ read PC s=word pc /\
          read SP s=word_add sp (word 192) /\ read X8 s=out /\ read X1 s=data /\ read X2 s=n /\ read X30 s=lr /\
          read X29 s=oldfp /\ read X19 s=r19 /\ read X20 s=r20 /\ read X21 s=r21)
     (\s. read PC s=word 0x38fb5c /\ read X30 s=word 0x38f820 /\ read SP s=sp /\
          read X19 s=out /\ read X20 s=n /\ read X21 s=data /\ read X29 s=word_add sp (word 144) /\
          read (memory :> bytes64(word_add sp (word 144))) s=oldfp /\ read (memory :> bytes64(word_add sp (word 152))) s=lr /\
          read (memory :> bytes64(word_add sp (word 160))) s=r21 /\ read (memory :> bytes64(word_add sp (word 176))) s=r20 /\
          read (memory :> bytes64(word_add sp (word 184))) s=r19)
     (MAYCHANGE [PC;SP;X19;X20;X21;X29;X30] ,, MAYCHANGE [memory :> bytes(sp,192)] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN DISCH_THEN(fun h->STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
     ARM_SIM_TAC CLIENT_NITRO_HASH_EXEC (1--9) THEN REWRITE_TAC[CONJUNCT1 h] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CLIENT_NITRO_HASH_ROUTINE_CALL = prove
 (`!pc sp out data n. pc=0x38f7fc ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_nitro_mc /\ read PC s=word(pc+36) /\
          read X0 s=word 0x598570 /\ read X19 s=out /\ read X20 s=n /\ read X21 s=data /\ read SP s=sp)
     (\s. read PC s=word 0x38fe28 /\ read X30 s=word 0x38f834 /\
          read X8 s=sp /\ read X0 s=word 0x598570 /\ read X1 s=data /\ read X2 s=n /\ read SP s=sp /\
          read X19 s=out /\ read X20 s=sp)
     (MAYCHANGE [PC;X1;X2;X8;X20;X30] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN DISCH_THEN(fun h-> ARM_SIM_TAC CLIENT_NITRO_HASH_EXEC (1--5) THEN REWRITE_TAC[h] THEN
      CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)));;

let CLIENT_NITRO_HASH_ACCEPT = prove
 (`!pc sp out lr oldfp r19 r20 r21 d0 d1 d2.
    pc=0x38f7fc /\ aligned 16 sp /\ nonoverlapping (sp,192) (word pc,212) /\
    nonoverlapping (sp,192) (out,49) /\ nonoverlapping (out,49) (word pc,212) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_nitro_mc /\ read PC s=word(pc+56) /\ read SP s=sp /\
          read X19 s=out /\ read X20 s=sp /\ read X29 s=word_add sp (word 144) /\
          read (memory :> bytes32 sp) s=word 0 /\ read (memory :> bytes64(word_add sp (word 72))) s=word 48 /\
          read (memory :> bytes128(word_add sp (word 8))) s=d0 /\ read (memory :> bytes128(word_add sp (word 24))) s=d1 /\
          read (memory :> bytes128(word_add sp (word 40))) s=d2 /\
          read (memory :> bytes64(word_add sp (word 144))) s=oldfp /\ read (memory :> bytes64(word_add sp (word 152))) s=lr /\
          read (memory :> bytes64(word_add sp (word 160))) s=r21 /\ read (memory :> bytes64(word_add sp (word 176))) s=r20 /\
          read (memory :> bytes64(word_add sp (word 184))) s=r19)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 192) /\
          read X29 s=oldfp /\ read X19 s=r19 /\ read X20 s=r20 /\ read X21 s=r21 /\
          read (memory :> bytes8 out) s=word 1 /\ read (memory :> bytes128(word_add out (word 1))) s=d0 /\
          read (memory :> bytes128(word_add out (word 17))) s=d1 /\ read (memory :> bytes128(word_add out (word 33))) s=d2)
     (MAYCHANGE [PC;SP;X1;X8;X19;X20;X21;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 80),64);memory :> bytes(out,49)] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN DISCH_THEN(fun h->STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
     REWRITE_TAC[SOME_FLAGS] THEN ARM_SIM_TAC CLIENT_NITRO_HASH_EXEC (1--25) THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC THEN W(fun(_,g)->failwith("Rust output: "^string_of_term g))));;

let CLIENT_NITRO_HASH_WRONG_LENGTH = prove
 (`!pc sp out len lr. pc=0x38f7fc /\ val len<65 /\ ~(val len=48) /\ aligned 16 sp /\
    nonoverlapping (sp,192) (word pc,212) /\ nonoverlapping (sp,192) (out,49) /\ nonoverlapping (out,49) (word pc,212) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) client_nitro_mc /\ read PC s=word(pc+56) /\ read SP s=sp /\
          read X19 s=out /\ read X20 s=sp /\ read X29 s=word_add sp (word 144) /\
          read (memory :> bytes32 sp) s=word 0 /\ read (memory :> bytes64(word_add sp (word 72))) s=len /\
          read (memory :> bytes64(word_add sp (word 152))) s=lr)
     (\s. read PC s=lr /\ read SP s=word_add sp (word 192) /\ read (memory :> bytes8 out) s=word 0)
     (MAYCHANGE [PC;SP;X1;X8;X19;X20;X21;X29;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 80),64);memory :> bytes(out,1)] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN DISCH_THEN(fun h->STRIP_ASSUME_TAC(CONJUNCT2 h) THEN
     SUBGOAL_THEN `~(65<=val(len:int64))` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
     SUBGOAL_THEN `~(len=word 48:int64)` ASSUME_TAC THENL
      [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(CONV_RULE WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
     SUBGOAL_THEN `~(val(word_sub (len:int64) (word 48))=0)` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[VAL_EQ_0;WORD_RULE `word_sub x y=word 0 <=> x=y`];ALL_TAC] THEN
     REWRITE_TAC[SOME_FLAGS] THEN ARM_SIM_TAC CLIENT_NITRO_HASH_EXEC (1--19) THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC
     THEN W(fun(_,g)->failwith("Rust length rejection: "^string_of_term g))));;
