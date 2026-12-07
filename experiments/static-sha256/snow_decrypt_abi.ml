let snow_decrypt_spills from_stack into_stack term =
  let vars,body = strip_forall term in
  let layout,judgment = dest_imp body in
  let head,args = strip_comb judgment in
  let attach pred properties = let s,old = dest_abs pred in
    mk_abs(s,mk_conj(old,vsubst [s,`s:armstate`] properties)) in
  let regs = `read X19 s = (saved19:int64) /\ read X20 s = (saved20:int64)` in
  let slots = `read (memory :> bytes64(word_add sp (word 168))) s = (saved19:int64) /\
               read (memory :> bytes64(word_add sp (word 160))) s = (saved20:int64)` in
  let pre = if from_stack then slots else regs in
  let post = if into_stack then slots else regs in
  match args with
  | [step;before;after;frame] ->
    list_mk_forall(vars @ [`saved19:int64`;`saved20:int64`],
      mk_imp(layout,list_mk_comb(head,[step;attach before pre;attach after post;frame])))
  | _ -> failwith "expected ARM ensures";;

let snow_decrypt_save_spills term = snow_decrypt_spills false true (aead_noise_saved_link true term);;

let CANDIDATE_SNOW_DECRYPT_AUTH_INPUT_SAVED =
  aead_noise_auth_input_with snow_decrypt_save_spills;;

let CANDIDATE_SNOW_DECRYPT_COMPUTED_TAG_SAVED =
  aead_noise_computed_tag_with snow_decrypt_save_spills [`lr:int64`;`saved19:int64`;`saved20:int64`]
    CANDIDATE_SNOW_DECRYPT_AUTH_INPUT_SAVED;;
(* The common detached epilogue restores the two registers that Snow uses
   to select its Result destination and plaintext length. *)
let CANDIDATE_SNOW_DECRYPT_RESTORE =
  let image = AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC in
  let drop = SPECL [`0xb43d40`;`word_add obj (word 56):int64`;`word(pc+864):int64`]
                   CANDIDATE_AEAD_DROP_KEYSTREAM in
  let drop = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;image] drop) in
  let native = prove
  (`!pc sp obj (status:int32) lr saved19 saved20. pc = 0xb446c0 /\ aligned 16 sp /\
     ALLPAIRS nonoverlapping [(word_add obj (word 56),129)] [(word pc,964);(word 0xb43d40,264);(sp,176)]
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s = word(pc+856) /\
           aligned_bytes_loaded s (word 0xb43d40) aead_stream_drop_mc /\ read SP s = sp /\
           read X19 s = obj /\ read X22 s = word_zx status /\ read (memory :> bytes64(word_add sp (word 88))) s = lr /\
           read (memory :> bytes64(word_add sp (word 168))) s = saved19 /\ read (memory :> bytes64(word_add sp (word 160))) s = saved20)
      (\s. read PC s = lr /\ read SP s = word_add sp (word 176) /\ read X0 s = word_zx status /\
           read X19 s = saved19 /\ read X20 s = saved20 /\
           read (memory :> bytes512(word_add obj (word 56))) s = word 0 /\
           read (memory :> bytes512(word_add obj (word 120))) s = word 0 /\ read (memory :> bytes8(word_add obj (word 184))) s = word 0)
      (MAYCHANGE [PC;SP;X0;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add obj (word 56),129)])`,
   REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;image] THEN STRIP_TAC THEN
   UNDISCH_TAC `pc = 0xb446c0` THEN DISCH_THEN(fun address ->
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_DETACHED_DECRYPT_EXEC (1--2) THEN
   SUBGOAL_THEN `read PC s2 = word 0xb43d40` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[] THEN REWRITE_TAC[address] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV);ALL_TAC] THEN
   MP_TAC drop THEN ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
   ARM_BIGSTEP_TAC AEAD_DETACHED_DECRYPT_EXEC "s3" THEN TRY (ASM_REWRITE_TAC[] THEN REWRITE_TAC[address] THEN CONV_TAC (NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN NO_TAC) THEN
   ARM_STEPS_TAC AEAD_DETACHED_DECRYPT_EXEC (4--28) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   REPEAT CONJ_TAC THEN (CONV_TAC WORD_BLAST ORELSE
    (CONV_TAC (READ_MEMORY_SPLIT_CONV 4) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
     CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN BITBLAST_TAC)))) in
  CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[] (SPEC `0xb446c0` native));;
(* Preserve Snow's result pointer and zero plaintext length across both
   sides of the detached authentication decision. *)
let CANDIDATE_SNOW_DECRYPT_DETACHED_RETURN =
  let goal = snow_decrypt_spills false false (concl CANDIDATE_AEAD_NOISE_AUTHENTICATE_RETURN) in
  let computed = INST [`0xb446c0`,`pc:num`] (SPEC_ALL CANDIDATE_SNOW_DECRYPT_COMPUTED_TAG_SAVED) in
  let actual = `word_add sp (word 64):int64` in
  let tagvalue = `aead_noise_empty_tag (r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)
                    (h0:int32,h1:int32,h2:int32,h3:int32,h4:int32) lo hi (p:int32,q:int32,u:int32,t:int32)` in
  let route = SPECL [`0xb446c0`;`sp:int64`;actual;`tag:int64`;tagvalue;`expected:int128`;
                     `obj:int64`;`dst:int64`;`word 0:int64`] CANDIDATE_AEAD_VERIFY_AND_ROUTE in
  let stream = SPECL [`word_sub sp (word 96):int64`;`word_add obj (word 56):int64`;`dst:int64`;`word 0xb44a18:int64`]
                     CANDIDATE_AEAD_STREAM_APPLY_EMPTY in
  let restore flag = SPECL [`sp:int64`;`obj:int64`;flag;`lr:int64`;`saved19:int64`;`saved20:int64`] CANDIDATE_SNOW_DECRYPT_RESTORE in
  let rules = [ALLPAIRS;ALL;SOME_FLAGS;C_ARGUMENTS;GSYM aead_noise_empty_tag;WORD_ZX_0;WORD_ZX_1;AEAD_COMPARE_BYTE_IMAGE;
    AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC;AEAD_STREAM_BULK_IMAGE;
    AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
    WORD_RULE `word_add (word_add obj (word 56)) (word 128):int64 = word_add obj (word 184)`;
    WORD_RULE `word_add (word_sub sp (word 96)) (word 96):int64 = sp`;
    WORD_RULE `word_sub (word_sub sp (word 96)) (word 176):int64 = word_sub sp (word 272)`;
    WORD_RULE `word_add (word_add sp (word 64)) (word 16):int64 = word_add sp (word 80)`] in
  let apply name th = MP_TAC(CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC AEAD_DETACHED_DECRYPT_EXEC name THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ASM_CASES_TAC (mk_eq(tagvalue,`expected:int128`)) THEN ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    apply "s1" computed THEN apply "s2" route THENL
    [apply "s3" stream THEN apply "s4" (restore `word 0:int32`);apply "s3" (restore `word 1:int32`)] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_SNOW_DECRYPT_DETACHED_RFC8439 =
  aead_rfc8439_authenticate_return CANDIDATE_SNOW_DECRYPT_DETACHED_RETURN;;

let CANDIDATE_SNOW_DECRYPT_DETACHED_FRESH_KEY =
  aead_fresh_key_return CANDIDATE_SNOW_DECRYPT_DETACHED_RFC8439;;
