(* The enclosing Noise writer keeps its state and output pointers, vtable
   pointer and digest-call arguments in these AAPCS64 registers. *)
let snow_encrypt_writer_regs = new_definition
 `!bank s. snow_encrypt_writer_regs (bank:num->int64) s <=>
    read X19 s = bank 19 /\ read X20 s = bank 20 /\ read X21 s = bank 21 /\ read X22 s = bank 22 /\
    read X24 s = bank 24 /\ read X25 s = bank 25 /\ read X26 s = bank 26 /\ read X29 s = bank 29`;;

let snow_encrypt_writer_slots = new_definition
 `!sp bank s. snow_encrypt_writer_slots sp (bank:num->int64) s <=>
    read (memory :> bytes64(word_add sp (word 600))) s = bank 19 /\
    read (memory :> bytes64(word_add sp (word 592))) s = bank 20 /\
    read (memory :> bytes64(word_add sp (word 584))) s = bank 21 /\
    read (memory :> bytes64(word_add sp (word 576))) s = bank 22 /\
    read (memory :> bytes64(word_add sp (word 560))) s = bank 24 /\
    read (memory :> bytes64(word_add sp (word 552))) s = bank 25 /\
    read (memory :> bytes64(word_add sp (word 544))) s = bank 26 /\
    read (memory :> bytes64(word_add sp (word 512))) s = bank 29`;;

let snow_encrypt_writer_bank from_slots to_slots goal =
  let vars,body = strip_forall goal in
  let geom,judgment = dest_imp body in
  let head,args = strip_comb judgment in
  let bank = `bank:num->int64` in
  let attach slots pred =
    let s,old = dest_abs pred in
    let values = if slots then SPECL [`sp:int64`;bank;s] snow_encrypt_writer_slots
                 else SPECL [bank;s] snow_encrypt_writer_regs in
    mk_abs(s,mk_conj(old,rhs(concl values))) in
  match args with
  | [step;pre;post;frame] ->
    list_mk_forall(vars @ [bank],mk_imp(geom,list_mk_comb(head,[step;attach from_slots pre;attach to_slots post;frame])))
  | _ -> failwith "expected ARM ensures";;

let CANDIDATE_SNOW_ENCRYPT_ENTRY_SAVED =
  let copy = SPECL [`pc+306928`;`dst:int64`;`src:int64`;`word(pc+84):int64`] CANDIDATE_SNOW_MEMCPY_EMPTY in
  prove(snow_encrypt_writer_bank false true (concl CANDIDATE_SNOW_ENCRYPT_EMPTY_ENTRY),
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALLPAIRS;ALL;SOME_FLAGS;SNOW_MEMCPY_IMAGE] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_NOISE_ENCRYPT_EXEC (1--11) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `~(v < 0)`;WORD_SUB_0]) THEN ARM_STEPS_TAC AEAD_NOISE_ENCRYPT_EXEC (12--21) THEN
    MP_TAC(REWRITE_RULE[SOME_FLAGS;SNOW_MEMCPY_IMAGE] copy) THEN ARM_BIGSTEP_TAC AEAD_NOISE_ENCRYPT_EXEC "s22" THEN
    TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_SNOW_ENCRYPT_RESULT_RESTORED = prove
 (snow_encrypt_writer_bank true false (concl CANDIDATE_SNOW_ENCRYPT_EMPTY_RESULT),
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `15 <= val(cap:int64) /\ ~(val(word_sub cap (word 15)) = 0)` STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[VAL_WORD_SUB_EQ_0;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
     CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_NOISE_ENCRYPT_EXEC (1--49) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0]);;

let CANDIDATE_SNOW_ENCRYPT_POST_KEY_RESTORED =
  snow_encrypt_post_key_via (snow_encrypt_writer_bank true false) CANDIDATE_SNOW_ENCRYPT_RESULT_RESTORED [`bank:num->int64`];;

let CANDIDATE_SNOW_ENCRYPT_HANDSHAKE_WRITER_ABI =
  let bank = `bank:num->int64` and pc = `0xb42330` in
  let entry = INST [pc,`pc:num`] (SPEC_ALL CANDIDATE_SNOW_ENCRYPT_ENTRY_SAVED) in
  let tail = SPECL [`sp:int64`;`ad:int64`;`dst:int64`;`cap:int64`;`snow_key_raw(snow_chacha_initial k nonce)`;
    `snow_key_pad(snow_chacha_initial k nonce)`;`lo:int128`;`hi:int128`;`lr:int64`;bank] CANDIDATE_SNOW_ENCRYPT_POST_KEY_RESTORED in
  let rules = [snow_encrypt_return_layout;snow_encrypt_return_code;SOME_FLAGS;ALL;ALLPAIRS;C_ARGUMENTS;
    SNOW_MEMCPY_IMAGE;SNOW_STREAM_BLOCK_IMAGE;SNOW_STREAM_BULK_IMAGE;SNOW_POLY_KEY_IMAGE;
    AEAD_FINAL_CODE_IMAGE `aead_detached_encrypt_mc:byte list` AEAD_DETACHED_ENCRYPT_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC;
    AEAD_FINAL_WRAPPER_IMAGE;AEAD_FINAL_BACKEND_IMAGE;AEAD_PROC_IMAGE;AEAD_POLY_BLOCK_IMAGE] in
  let apply name th = MP_TAC(CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th)) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ARM_BIGSTEP_TAC AEAD_NOISE_ENCRYPT_EXEC name THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  REWRITE_RULE[GSYM snow_encrypt_writer_regs]
    (prove(snow_encrypt_writer_bank false false (concl CANDIDATE_SNOW_ENCRYPT_EMPTY_HANDSHAKE),
      REPEAT GEN_TAC THEN REWRITE_TAC rules THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
      ENSURES_INIT_TAC "s0" THEN apply "s1" entry THEN apply "s2" (SPEC_ALL CANDIDATE_SNOW_ENCRYPT_KEY_DERIVATION) THEN
      apply "s3" tail THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[snow_handshake_tag]));;
