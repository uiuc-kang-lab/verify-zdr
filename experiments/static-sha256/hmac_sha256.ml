(* Both adapter invocations are discharged by the concrete adapter theorem.
   D carries persistent code, the linked IV and the receiver's boxed SHA-256
   pointer across the caller. asp is the adapter frame immediately below sp,
   and (ms,mn) is the private stack used by input and result. *)

let CANDIDATE_SHA256_HMAC_SUBROUTINE =
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let aggregate =
    `MAYCHANGE [SP; X18; X19; X20; X21; X22; X23; X24; X29; X30] ,,
     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(sp,192); memory :> bytes(asp,96);
                memory :> bytes(obj,105); memory :> bytes(ms,mn);
                memory :> bytes(result,32)]` in
  let restrict = prove
    (`!(D:armstate->bool) F G. (!s s'. D s /\ F s s' ==> D s') /\ G subsumed F
              ==> (!s s'. D s /\ G s s' ==> D s')`,
     REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  let stable =
    MATCH_MP_TAC restrict THEN EXISTS_TAC aggregate THEN CONJ_TAC THENL
     [USE_THEN "stable" ACCEPT_TAC; REWRITE_TAC (ETA_AX::abi) THEN SUBSUMED_MAYCHANGE_TAC] in
  let arithmetic = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) in
  let geom = REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC) in
  let adapter left right n dst ret =
    let th = arithmetic (INST
      [`0xb0ec5c`,`pc:num`; `asp:int64`,`sp:int64`; left,`left:int64`;
       right,`right:int64`; `word 64:int64`,`nl:int64`; n,`nr:int64`;
       dst,`out:int64`; ret,`lr:int64`] (SPEC_ALL CANDIDATE_HASH_SUBROUTINE)) in
    MP_TAC th THEN ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[ALL; ALLPAIRS] THEN geom; ALL_TAC] THEN
      CONJ_TAC THENL [stable; ALL_TAC] THEN CONJ_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "input" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "result" ACCEPT_TAC];
      DISCH_THEN(fun th ->
        let _,pre,post,frame = match snd(strip_comb(concl th)) with
          [a;b;c;d] -> a,b,c,d | _ -> failwith "expected adapter ensures" in
        MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
         [REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC;
          ENSURES_PRECONDITION_TAC pre THEN CONJ_TAC THENL
           [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
            USE_THEN "bindings" (fun binding -> FIRST_ASSUM (STRIP_ASSUME_TAC o MP (SPEC `s:armstate` binding))) THEN
            ASM_REWRITE_TAC[];
            ENSURES_POSTCONDITION_TAC post THEN CONJ_TAC THENL [BETA_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ACCEPT_TAC th]]])] in
  prove
   (`!sp asp result receiver obj key data len fp lr x19 x20 ms mn D.
     (aligned 16 sp /\ aligned 16 asp /\ word_add asp (word 96) = sp /\
      val sp + 192 < 2 EXP 64 /\
      ALLPAIRS nonoverlapping [(sp,192);(asp,96);(obj,105);(ms,mn);(result,32)]
        [(word 0xb0740c,284);(word 0xb0ec5c,272);(word 0xb4153c,24);
         (word 0xb4282c,36);(word 0x202d18,16);(word 0x202d28,16)] /\
      ALLPAIRS nonoverlapping [(sp,192)]
        [(asp,96);(obj,105);(ms,mn);(result,32);(key,32);(data,val len);(receiver,56)] /\
      ALLPAIRS nonoverlapping [(result,32)] [(asp,96);(obj,105);(ms,mn);(receiver,56)] /\
      ALLPAIRS nonoverlapping [(asp,96)] [(receiver,56);(obj,105);(ms,mn)]) /\
     (!s. D s ==>
       aligned_bytes_loaded s (word 0xb0ec5c) candidate_hash_mc /\
       aligned_bytes_loaded s (word 0xb4282c) sha256_reset_mc /\
       read (memory :> bytes64(word_add receiver (word 32))) s = obj /\
       read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
       read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f) /\
     (!s s'. D s /\
       (MAYCHANGE [SP; X18; X19; X20; X21; X22; X23; X24; X29; X30] ,,
        MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,192); memory :> bytes(asp,96);
                   memory :> bytes(obj,105); memory :> bytes(ms,mn);
                   memory :> bytes(result,32)]) s s' ==> D s') /\
     (!src n ret.
       (((src = sp \/ src = word_add sp (word 64)) /\ n = word 64 /\ ret = word 0xb0eca4) \/
        ((src = data /\ n = len \/ src = word_add sp (word 128) /\ n = word 32) /\
         ret = word 0xb0ecb4)) ==>
       ensures arm
        (\s. D s /\ read PC s = word 0xb42750 /\ read SP s = asp /\ read X30 s = ret /\
             C_ARGUMENTS [obj;src;n] s /\ read (memory :> bytes8(word_add obj (word 104))) s = word 0)
        (\s. read PC s = ret /\ read (memory :> bytes8(word_add obj (word 104))) s = word(val n MOD 64))
        (MAYCHANGE [X18; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(obj,105); memory :> bytes(ms,mn)])) /\
     ensures arm
       (\s. D s /\ read PC s = word 0xb42850 /\ read SP s = asp /\ read X30 s = word 0xb0eccc /\
            C_ARGUMENTS [obj;asp;word 32] s /\ val(read (memory :> bytes8(word_add obj (word 104))) s) < 64)
       (\s. read PC s = word 0xb0eccc)
       (MAYCHANGE [X18; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(obj,105); memory :> bytes(ms,mn); memory :> bytes(asp,32)])
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word 0xb0740c) candidate_hmac_mc /\ read PC s = word 0xb0740c /\
            aligned_bytes_loaded s (word 0xb4153c) clear_bytes_mc /\
            D s /\ read SP s = word_add sp (word 192) /\
            C_ARGUMENTS [result;receiver;key;data;len] s /\
            read X29 s = fp /\ read X30 s = lr /\ read X19 s = x19 /\ read X20 s = x20)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
            read X19 s = x19 /\ read X20 s = x20 /\ read X29 s = fp /\ read X30 s = lr /\
            read (memory :> bytes(sp,64)) s = 0 /\
            read (memory :> bytes(word_add sp (word 64),64)) s = 0 /\
            read (memory :> bytes256(word_add sp (word 128))) s = word 0)
       (MAYCHANGE [SP; X18; X19; X20; X29; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,192); memory :> bytes(result,32); memory :> bytes(asp,96);
                   memory :> bytes(obj,105); memory :> bytes(ms,mn)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "bindings") (CONJUNCTS_THEN2 (LABEL_TAC "stable")
       (CONJUNCTS_THEN2 (LABEL_TAC "input") (LABEL_TAC "result"))))) THEN
    MATCH_MP_TAC(arithmetic (SPECL
      [`0xb0740c`;`sp:int64`;`result:int64`;`receiver:int64`;`key:int64`;`data:int64`;
       `len:int64`;`fp:int64`;`lr:int64`;`x19:int64`;`x20:int64`;`asp:int64`;`96`;
       `obj:int64`;`105`;`ms:int64`;`mn:num`;`D:armstate->bool`] CANDIDATE_HMAC_SUBROUTINE_PADS_ZERO)) THEN
    CONJ_TAC THENL [REWRITE_TAC[ALL;ALLPAIRS] THEN geom; ALL_TAC] THEN
    CONJ_TAC THENL [stable; ALL_TAC] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)) THENL
     [adapter `sp:int64` `data:int64` `len:int64` `word_add sp (word 128):int64` `word 0xb07464:int64`;
      adapter `word_add sp (word 64):int64` `word_add sp (word 128):int64` `word 32:int64`
              `result:int64` `word 0xb07480:int64`]);;
