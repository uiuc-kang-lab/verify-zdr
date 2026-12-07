(* Conditional functional-correctness composition for the linked HMAC caller.
 * H is the valid native hash domain for this receiver, code and storage.
 * The hash contract below applies only to the two actual argument tuples.
 * Its frame admits writes to the digest/result and to explicit private
 * stack and state regions. Hash arithmetic is immaterial to pad cleanup. *)

let HMAC_STABLE_FRAME_RULE = prove
 (`!H F C P Q.
     (!s s'. H s /\ F s s' ==> H s') /\ C subsumed F /\ ensures arm P Q C
     ==> ensures arm (\s. P s /\ H s) (\s. Q s /\ H s) C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subsumed] THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN ASM_MESON_TAC[]);;

let HMAC_SUBROUTINE_PADS_ZERO =
  let inst = vsubst [hmac_hash_offset,`hashpc:num`;
                     mk_small_numeral (225704 + hmac_call_delta),`helper:num`;
                     hmac_wipe_adapter_offset,`adapter:num`] in
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  let local_frame = `MAYCHANGE [SP; X19; X20; X29; X30] ,,
                     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                     MAYCHANGE [memory :> bytes(sp,192)]` in
  let protected = inst
    `aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
     aligned_bytes_loaded s (word(pc + adapter)) noise_wipe_mc /\
     read SP s = sp /\ read X29 s = word_add sp (word 160) /\
     read X19 s = receiver /\ read X20 s = result /\
     read (memory :> bytes64(word_add sp (word 160))) s = fp /\
     read (memory :> bytes64(word_add sp (word 168))) s = lr /\
     read (memory :> bytes64(word_add sp (word 176))) s = x20 /\
     read (memory :> bytes64(word_add sp (word 184))) s = x19` in
  let live extra = mk_abs(`s:armstate`,mk_conj(protected,extra)) in
  let apply th =
    MP_TAC (REWRITE_RULE abi th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC
      (map (fun ex -> CONJ (fst ex) TRUTH) [HMAC_EXEC;CLEAR_BYTES_EXEC;NOISE_WIPE_EXEC])
      "s0" "s1" THEN ASM_REWRITE_TAC[] in
  let local th =
    let frame = rand(concl th) in
    let below = prove(vsubst [frame,`C:armstate->armstate->bool`; local_frame,`large:armstate->armstate->bool`] `(C:armstate->armstate->bool) subsumed large`,
                      REWRITE_TAC abi THEN SUBSUMED_MAYCHANGE_TAC) in
    USE_THEN "domain" (fun stable ->
      apply (BETA_RULE (MATCH_MP HMAC_STABLE_FRAME_RULE
        (CONJ stable (CONJ below th))))) in
  let hash args =
    USE_THEN "hash" (fun th -> apply (REWRITE_RULE[] (SPECL args th))) in
  prove
   (inst `!pc sp result receiver key data len fp lr x19 x20 hs ns hd nd H.
     (aligned 16 sp /\ val sp + 192 < 2 EXP 64 /\
      ALLPAIRS nonoverlapping [(sp,192); (result,32); (hs,ns); (hd,nd)]
        [(word pc,292); (word(pc + helper),24); (word(pc + adapter),12);
         (word(pc + hashpc),164)] /\
      ALLPAIRS nonoverlapping [(sp,192)] [(result,32); (hs,ns); (hd,nd);
                                             (key,32); (data,val len); (receiver,64)] /\
      ALLPAIRS nonoverlapping [(result,32)] [(hs,ns); (hd,nd); (receiver,64)]) /\
     (!s s'. H s /\
             (MAYCHANGE [SP; X19; X20; X29; X30] ,,
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(sp,192)]) s s' ==> H s') /\
     (!left right n dst ret.
        ((left = sp /\ right = data /\ n = len /\
          dst = word_add sp (word 128) /\ ret = word(pc + 88)) \/
         (left = word_add sp (word 64) /\ right = word_add sp (word 128) /\
          n = word 32 /\ dst = result /\ ret = word(pc + 116)))
        ==> ensures arm
          (\s. H s /\ read PC s = word(pc + hashpc) /\
               read SP s = sp /\ read X30 s = ret /\ read X8 s = dst /\
               C_ARGUMENTS [receiver;left;word 64;right;n] s)
          (\s. H s /\ read PC s = ret)
          (MAYCHANGE [X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(dst,32); memory :> bytes(hs,ns);
                      memory :> bytes(hd,nd)]))
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) hmac_mc /\ read PC s = word pc /\
            aligned_bytes_loaded s (word(pc + helper)) clear_bytes_mc /\
            aligned_bytes_loaded s (word(pc + adapter)) noise_wipe_mc /\
            H s /\ read SP s = word_add sp (word 192) /\
            C_ARGUMENTS [result;receiver;key;data;len] s /\
            read X29 s = fp /\ read X30 s = lr /\
            read X19 s = x19 /\ read X20 s = x20)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
            read X19 s = x19 /\ read X20 s = x20 /\ read X29 s = fp /\ read X30 s = lr /\
            read (memory :> bytes(sp,64)) s = 0 /\
            read (memory :> bytes(word_add sp (word 64),64)) s = 0)
       (MAYCHANGE [SP; X19; X20; X29; X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(sp,192); memory :> bytes(result,32);
                   memory :> bytes(hs,ns); memory :> bytes(hd,nd)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "domain") (LABEL_TAC "hash"))) THEN
    REWRITE_TAC abi THEN
    ENSURES_SEQUENCE_TAC (inst `pc + hashpc`) (live
     `H s /\ read X30 s = word(pc + 88) /\ read X8 s = word_add sp (word 128) /\
      C_ARGUMENTS [receiver;sp;word 64;data;len] s`) THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`pc:num`;`sp:int64`;`result:int64`;`receiver:int64`;`key:int64`;
                    `data:int64`;`len:int64`;`fp:int64`;`lr:int64`;`x19:int64`;`x20:int64`]
             HMAC_FIRST_HASH_CALL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC; DISCH_THEN local]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 88` (live `(H:armstate->bool) s`) THEN
    CONJ_TAC THENL [hash [`sp:int64`;`data:int64`;`len:int64`;
                          `word_add sp (word 128):int64`;`word(pc + 88):int64`]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC (inst `pc + hashpc`) (live
     `H s /\ read X30 s = word(pc + 116) /\ read X8 s = result /\
      C_ARGUMENTS [receiver;word_add sp (word 64);word 64;word_add sp (word 128);word 32] s`) THEN
    CONJ_TAC THENL [local (SPECL [`pc:num`;`sp:int64`;`result:int64`;`receiver:int64`]
                                HMAC_SECOND_HASH_CALL); ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 116` (live `(H:armstate->bool) s`) THEN
    CONJ_TAC THENL [hash [`word_add sp (word 64):int64`;`word_add sp (word 128):int64`;
                          `word 32:int64`;`result:int64`;`word(pc + 116):int64`]; ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`;`sp:int64`;`receiver:int64`;`lr:int64`;`fp:int64`;
                  `x19:int64`;`x20:int64`] HMAC_POSTHASH_RESTORE_PADS_ZERO) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);
                    DISCH_THEN apply]);;
