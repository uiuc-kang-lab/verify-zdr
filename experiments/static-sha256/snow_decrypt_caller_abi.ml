(* Snow saves X19 through X29 on entry and restores them on both result paths.
   The Noise caller uses those registers after the cipher returns. *)
let snow_reader_saved = map (fun (reg,off) ->
  reg,mk_var("saved"^fst(dest_const reg),`:int64`),mk_small_numeral off)
  [`X19`,600;`X20`,592;`X21`,584;`X22`,576;`X23`,568;`X24`,560;
   `X25`,552;`X26`,544;`X27`,536;`X28`,528;`X29`,512];;

let snow_reader_registers =
  list_mk_conj(map (fun (reg,value,_) ->
    vsubst[reg,`r:(armstate,int64)component`;value,`v:int64`] `read (r:(armstate,int64)component) s = v`)
    snow_reader_saved);;

let snow_reader_slots base =
  list_mk_conj(map (fun (_,value,offset) ->
    vsubst[base,`base:int64`;offset,`n:num`;value,`v:int64`]
      `read (memory :> bytes64(word_add base (word n))) s = (v:int64)`) snow_reader_saved);;

let snow_reader_add_properties th before after =
  let layout,ens = dest_imp(concl(SPEC_ALL th)) in
  let h,a = strip_comb ens in
  let extend pred prop = let s,b=dest_abs pred in
    mk_abs(s,mk_conj(b,vsubst[s,`s:armstate`] prop)) in
  mk_imp(layout,list_mk_comb(h,[hd a;extend (el 1 a) before;extend (el 2 a) after;el 3 a]));;

let CANDIDATE_SNOW_DECRYPT_ABI_ENTRY =
  let goal=snow_reader_add_properties CANDIDATE_SNOW_DECRYPT_EMPTY_ENTRY snow_reader_registers (snow_reader_slots `sp:int64`) in
  let copy = SPECL [`pc+308084`;`dst:int64`;`cipher:int64`;`word(pc+104):int64`] CANDIDATE_SNOW_MEMCPY_EMPTY in
  GEN_ALL(prove(goal,REWRITE_TAC[C_ARGUMENTS;ALLPAIRS;ALL;SOME_FLAGS;SNOW_MEMCPY_IMAGE] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (1--13) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `a <= 0 <=> a=0`;VAL_EQ_0;WORD_SUB_EQ_0;WORD_SUB_0;MESON[] `(a=b /\ ~(b=a)) <=> F`]) THEN
    ARM_STEPS_TAC AEAD_NOISE_DECRYPT_EXEC (14--26) THEN MP_TAC(REWRITE_RULE[SOME_FLAGS;SNOW_MEMCPY_IMAGE] copy) THEN
    ARM_BIGSTEP_TAC AEAD_NOISE_DECRYPT_EXEC "s27" THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_SNOW_DECRYPT_ABI_RESULT =
  let goal=snow_reader_add_properties CANDIDATE_SNOW_DECRYPT_EMPTY_RESULT (snow_reader_slots `sp:int64`) snow_reader_registers in
  GEN_ALL(prove(goal,STRIP_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THENL
    [ARM_SIM_TAC AEAD_NOISE_DECRYPT_EXEC (1--44);ARM_SIM_TAC AEAD_NOISE_DECRYPT_EXEC (1--46)] THEN
    CONV_TAC WORD_RULE));;

let snow_reader_join_rules =
  [snow_decrypt_layout;snow_decrypt_images;ALLPAIRS;ALL;SOME_FLAGS;C_ARGUMENTS;
   AEAD_FINAL_WRAPPER_IMAGE;AEAD_FINAL_BACKEND_IMAGE;AEAD_PROC_IMAGE;AEAD_POLY_BLOCK_IMAGE;
   AEAD_COMPARE_BYTE_IMAGE;AEAD_STREAM_BULK_IMAGE;
   AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
   AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC;
   AEAD_FINAL_CODE_IMAGE `aead_detached_decrypt_mc:byte list` AEAD_DETACHED_DECRYPT_EXEC;
   WORD_RULE `word_sub (word_add stack (word 272)) (word 80):int64=word_add stack (word 192)`;
   WORD_RULE `word_sub (word_add stack (word 272)) (word 96):int64=word_add stack (word 176)`;
   WORD_RULE `word_sub (word_add stack (word 272)) (word 272):int64=stack`;
   WORD_RULE `word_add (word_sub (word_add stack (word 272)) (word 16)) (word 12):int64=word_add stack (word 268)`;
   WORD_RULE `word_sub (word_add stack (word 448)) (word 272):int64=word_add stack (word 176)`;
   WORD_RULE `word_sub (word_add stack (word 448)) (word 96):int64=word_add stack (word 352)`;
   WORD_RULE `word_sub (word_add stack (word 448)) (word 112):int64=word_add stack (word 336)`;
   GSYM WORD_ADD_ASSOC;GSYM WORD_ADD];;

let snow_reader_compose rules cuts goal =
  let apply name th = MP_TAC(CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE rules th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ARM_BIGSTEP_TAC AEAD_NOISE_DECRYPT_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC)] in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN EVERY (mapi(fun i th->apply ("s"^string_of_int(i+1)) th) cuts) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;

let CANDIDATE_SNOW_DECRYPT_ABI_FRESH_RETURN =
  let pc = `0xb41eac` and sp = `word_add stack (word 448):int64` and obj = `word_add stack (word 580):int64` in
  let valid = `snow_decrypt_valid raw (p:int32,q:int32,u:int32,t:int32) lo hi expected` in
  let goal=snow_reader_add_properties CANDIDATE_SNOW_DECRYPT_FRESH_KEY_RETURN (snow_reader_slots sp) snow_reader_registers in
  let start = SPECL [pc;sp;`ad:int64`;`cipher:int64`;`dst:int64`;`result:int64`] CANDIDATE_SNOW_DECRYPT_EMPTY_DISPATCH in
  let detached=INST [`word_add stack (word 272):int64`,`sp:int64`;obj,`obj:int64`;`cipher:int64`,`tag:int64`;
    `word 0xb421c0:int64`,`lr:int64`;`result:int64`,`saved19:int64`;`word 0:int64`,`saved20:int64`]
    (SPEC_ALL CANDIDATE_SNOW_DECRYPT_DETACHED_FRESH_KEY) in
  let finish=INST [pc,`pc:num`;sp,`sp:int64`;valid,`ok:bool`] (SPEC_ALL CANDIDATE_SNOW_DECRYPT_ABI_RESULT) in
  snow_reader_compose (snow_decrypt_valid::aead_poly_limbs::PAIR_EQ::aead_poly_pad::snow_reader_join_rules) [start;detached;finish] goal;;

let CANDIDATE_SNOW_DECRYPT_ABI_MATCH =
  let sp = `word_add stack (word 448):int64` and pc = `0xb41eac` in
  let iv = `snow_chacha_initial k nonce` in
  let raw=mk_comb(`snow_key_raw`,iv) and pad=mk_comb(`snow_key_pad`,iv) in
  let words=striplist dest_pair(rhs(concl(SPEC pad snow_poly_pad_words))) in
  let goal=snow_reader_add_properties CANDIDATE_SNOW_DECRYPT_MATCH snow_reader_registers snow_reader_registers in
  let entry=INST [pc,`pc:num`;sp,`sp:int64`] (SPEC_ALL CANDIDATE_SNOW_DECRYPT_ABI_ENTRY) in
  let derive=INST [sp,`sp:int64`] (SPEC_ALL CANDIDATE_SNOW_DECRYPT_KEY_DERIVATION) in
  let tail=INST ([raw,`raw:int128`;`val(cap:int64)`,`n:num`] @ zip words [`p:int32`;`q:int32`;`u:int32`;`t:int32`])
    (SPEC_ALL CANDIDATE_SNOW_DECRYPT_ABI_FRESH_RETURN) in
  let exact=REWRITE_RULE[GSYM(SPEC pad snow_poly_pad_words);SNOW_DECRYPT_DERIVED_TAG;GSYM SNOW_HANDSHAKE_TAG_RFC8439;VAL_EQ] tail in
  snow_reader_compose (SNOW_MEMCPY_IMAGE::SNOW_POLY_KEY_IMAGE::SNOW_STREAM_BLOCK_IMAGE::snow_reader_join_rules)
    [entry;derive;exact] goal;;
