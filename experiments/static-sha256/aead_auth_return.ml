(* Both outcomes run the same verified stream destructor before restoring
   the detached caller's link register. Preserve the driver status across it. *)
let CANDIDATE_AEAD_EMPTY_STATUS_RETURN = prove
 (`!sp obj lr (status:int32).
    aligned 16 sp /\ ALLPAIRS nonoverlapping [(word_add obj (word 56),129)]
      [(word 0xb446c0,964);(word 0xb43d40,264);(sp,176)]
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word 0xb446c0) aead_detached_decrypt_mc /\ read PC s = word 0xb44a18 /\
            aligned_bytes_loaded s (word 0xb43d40) aead_stream_drop_mc /\ read SP s = sp /\
            read X19 s = obj /\ read X22 s = word_zx status /\ read (memory :> bytes64(word_add sp (word 88))) s = lr)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 176) /\ read X0 s = word_zx status /\
            read (memory :> bytes512(word_add obj (word 56))) s = word 0 /\
            read (memory :> bytes512(word_add obj (word 120))) s = word 0 /\
            read (memory :> bytes8(word_add obj (word 184))) s = word 0)
       (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
        MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add obj (word 56),129)])`,
  let common = `read SP s = sp /\ read X19 s = obj /\ read X22 s = word_zx (status:int32) /\
                read (memory :> bytes64(word_add sp (word 88))) s = lr` in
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
     read X0 s = word_add obj (word 56) /\ read X30 s = word 0xb44a20`) THEN CONJ_TAC THENL
   [apply(SPECL [`0xb446c0`;`obj:int64`] CANDIDATE_AEAD_STREAM_DROP_CALL);ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `0xb44a20` (mid
    `read (memory :> bytes512(word_add obj (word 120))) s = word 0 /\
     read (memory :> bytes8(word_add obj (word 184))) s = word 0`) THEN CONJ_TAC THENL
   [apply(SPECL [`0xb43d40`;`word_add obj (word 56):int64`;`word 0xb44a20:int64`] CANDIDATE_AEAD_DROP_KEYSTREAM);
    apply(SPECL [`0xb446c0`;`sp:int64`;`obj:int64`;`lr:int64`;`status:int32`] CANDIDATE_AEAD_DETACHED_STATUS_RETURN)]);;

(* At the detached entry the fresh stream cursor is zero. Equality executes
   the real empty-payload XOR and both outcomes return through the same LR. *)
let CANDIDATE_AEAD_NOISE_AUTHENTICATE_RETURN =
  let driver = INST [`word 0:byte`,`cursor:byte`] (SPEC_ALL CANDIDATE_AEAD_NOISE_AUTHENTICATE) in
  let layout,ens = dest_imp(concl driver) in
  let head,args = strip_comb ens in
  let s,entry = dest_abs(el 1 args) in
  let authorized,_ = dest_cond(snd(dest_abs(el 2 args))) in
  let extra_layout = `ALLPAIRS nonoverlapping
      [((sp:int64),176);(word_sub sp (word 80),80);(word_sub sp (word 96),96);(word_sub sp (word 272),176);(obj,185)]
      [(word 0xb44cd4,908);(word 0xb44358,872)] /\
    ALLPAIRS nonoverlapping [(word_sub (sp:int64) (word 96),96);(word_sub sp (word 272),176)]
      [(word 0xb446c0,964);(word 0xb43d40,264);(obj,185);(sp,176)]` in
  let pre = mk_abs(s,mk_conj(entry,
    `aligned_bytes_loaded s (word 0xb44cd4) aead_stream_apply_mc /\
     aligned_bytes_loaded s (word 0xb44358) candidate_chacha_apply_mc`)) in
  let post = vsubst [authorized,`authenticated:bool`]
    `\s. read PC s = lr /\ read SP s = word_add sp (word 176) /\
         read X0 s = (if authenticated then word 0 else word 1) /\
         read (memory :> bytes512(word_add obj (word 56))) s = word 0 /\
         read (memory :> bytes512(word_add obj (word 120))) s = word 0 /\
         read (memory :> bytes8(word_add obj (word 184))) s = word 0` in
  let frame = mk_comb(mk_comb(`(,,):(armstate->armstate->bool)->(armstate->armstate->bool)->armstate->armstate->bool`,el 3 args),
    `MAYCHANGE [memory :> bytes(word_sub sp (word 96),96);memory :> bytes(word_sub sp (word 272),176);
                memory :> bytes(word_add obj (word 184),1)]`) in
  let stream = SPECL [`word_sub sp (word 96):int64`;`word_add obj (word 56):int64`;`dst:int64`;
                      `word 0xb44a18:int64`] CANDIDATE_AEAD_STREAM_APPLY_EMPTY in
  let finish = SPECL [`sp:int64`;`obj:int64`;`lr:int64`;`word 0:int32`] CANDIDATE_AEAD_EMPTY_STATUS_RETURN in
  let rules = [ALL;ALLPAIRS;SOME_FLAGS;C_ARGUMENTS;WORD_ZX_0;AEAD_STREAM_BULK_IMAGE;
    AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC;
    WORD_RULE `word_add (word_sub sp (word 96)) (word 96):int64 = sp`;
    WORD_RULE `word_sub (word_sub sp (word 96)) (word 176):int64 = word_sub sp (word 272)`;
    WORD_RULE `word_add (word_add obj (word 56)) (word 128):int64 = word_add obj (word 184)`] in
  let call state th = MP_TAC(REWRITE_RULE rules th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ((ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC AEAD_DETACHED_DECRYPT_EXEC state THEN
     TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(mk_imp(mk_conj(layout,extra_layout),list_mk_comb(head,[hd args;pre;post;frame])),
    REWRITE_TAC rules THEN STRIP_TAC THEN ASM_CASES_TAC authorized THEN ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN call "s1" driver THENL
     [call "s2" stream THEN call "s3" finish;ALL_TAC] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
