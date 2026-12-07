(* Resolve the Option discriminant and, for a present value, both SIMD halves.
   Every rejection goes through the actual writer epilogue. *)
let CANDIDATE_CLIENT_WRITER_CONTRIBUTION =
 let pc=`0x3849a4` and sp=`sp:int64` and lr=`lr:int64` and lo=`lo:int128` and hi=`hi:int128` in
 let rules=[C_ARGUMENTS;SHA_STREAM_CODE_IMAGE;fst CLIENT_NOISE_WRITER_EXEC;SOME_FLAGS] in
 let red=NUM_REDUCE_CONV THENC WORD_REDUCE_CONV in
 let call facts n t=let h=REWRITE_RULE facts(CONV_RULE red(REWRITE_RULE rules t)) in MP_TAC h THEN
   (if is_imp(concl h) then ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] else ALL_TAC) THEN
   ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
 let yes=SPECL[pc;sp]CLIENT_NOISE_WRITER_SOME and no=SPECL[pc;sp]CLIENT_NOISE_WRITER_NONE in
 let load=SPECL[pc;sp;lo;hi]CLIENT_NOISE_WRITER_LOAD_SHARED and check=SPECL[pc;sp;lo;hi]CLIENT_NOISE_WRITER_ZERO_CHECK in
 let zero=SPECL[pc;sp;lr]CLIENT_NOISE_WRITER_ZERO_RETURN and absent=SPECL[pc;sp;lr]CLIENT_NOISE_WRITER_ABSENT_RETURN in
 let hk=SPECL[pc;sp;`receiver:int64`;`state:int64`]CLIENT_NOISE_WRITER_HKDF_CALL in
 let begin_tac=REWRITE_TAC rules THEN CONV_TAC red THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC rules THEN CONV_TAC red THEN ASM_REWRITE_TAC[];ALL_TAC] in
 let finish=ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
 prove(`!sp receiver state lr present lo hi.
    aligned 16 sp /\ nonoverlapping(sp,368)(word 0x3849a4,784)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word 0x3849a4) client_noise_writer_mc /\ read PC s=word(0x3849a4+104) /\
          read SP s=sp /\ read X29 s=word_add sp(word 304) /\ read X19 s=state /\ read X21 s=receiver /\
          read(memory :> bytes64(word_add sp(word 312))) s=lr /\
          read(memory :> bytes8(word_add sp(word 224))) s=(if present then word 1 else word 0) /\
          (present ==> read(memory :> bytes128(word_add sp(word 225))) s=lo /\
                       read(memory :> bytes128(word_add sp(word 241))) s=hi /\
                       read(memory :> bytes128(word 0x201920)) s=noise_dh_mask))
     (\s. if present /\ ~(lo=word 0 /\ hi=word 0)
          then read PC s=word 0x384cb4 /\ read X30 s=word(0x3849a4+220) /\ read SP s=sp /\
               C_ARGUMENTS [word_add sp(word 144);receiver;state;word_add sp(word 80);word 32] s /\
               read(memory :> bytes128(word_add sp(word 80))) s=lo /\ read(memory :> bytes128(word_add sp(word 96))) s=hi
          else read PC s=lr /\ read X30 s=lr /\ read SP s=word_add sp(word 368) /\ read X0 s=word 0 /\
               (if present then read(memory :> bytes512(word_add sp(word 48))) s=word 0
                else read(memory :> bytes256(word_add sp(word 48))) s=word 0))
     (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X8;X9;X19;X20;X21;X22;X23;X28;X29;X30] ,,
      MAYCHANGE [Q0;Q1;Q2;Q3;Q4] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add sp(word 48),64)])`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `present:bool` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `lo:int128=word 0 /\ hi:int128=word 0` THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM(fun fact->STRIP_ASSUME_TAC fact THEN begin_tac THEN call [] "s1" yes THEN call [] "s2" load THEN call [fact] "s3" check THEN
     call [] "s4" (if is_neg(concl fact) then hk else zero) THEN finish);
    begin_tac THEN call [] "s1" no THEN call [] "s2" absent THEN finish]);;
