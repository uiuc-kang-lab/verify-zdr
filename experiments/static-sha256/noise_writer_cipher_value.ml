(* Snow's caller supplies nonce zero, returns to the actual Noise writer, and
   retires its key before invoking the transcript hash. The register bank
   includes the caller's state and destination pointers for the final copy. *)
let NOISE_WRITER_CIPHER_ENTRY_EXEC =
  cipher_caller_exec cipher_write_handshake_mc "noise_writer_value_entry_mc" 488 44;;

let CANDIDATE_NOISE_WRITER_CIPHER_ENTRY_REGS = SPEC `0xb06eb8` (prove
 (`!pc sp obj. ensures arm
     (\s. aligned_bytes_loaded s (word pc) cipher_write_handshake_mc /\ read PC s = word(pc+488) /\
          read X23 s = word 0xbae4f8 /\ read (memory :> bytes64(word 0xbae520)) s = word 0xb42330 /\
          read SP s = sp /\ read X29 s = word_add sp (word 304) /\ read X22 s = obj)
     (\s. read PC s = word 0xb42330 /\ read X30 s = word(pc+532) /\ read X26 s = word 16 /\
          C_ARGUMENTS [obj;word 0;word_add sp (word 32);word 32;word_add sp (word 303);word 0;
                       word_add sp (word 224);word 16] s)
     (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X6;X7;X8;X26;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ARM_SIM_TAC NOISE_WRITER_CIPHER_ENTRY_EXEC (1--11) THEN
  CONV_TAC WORD_RULE));;

let CANDIDATE_NOISE_WRITER_CIPHER_HASH_ENTRY =
  let bank = `\(i:num). if i=19 then state else if i=20 then dst else if i=21 then receiver
      else if i=22 then obj else if i=24 then word_add sp (word 160) else if i=25 then word 0xb41e90
      else if i=26 then word 16 else word_add sp (word 304):int64` in
  let nested = SPECL [`word_sub sp (word 608):int64`;`obj:int64`;`k:int256`;`word 0:int64`;
    `word_add sp (word 32):int64`;`word_add sp (word 303):int64`;`word_add sp (word 224):int64`;
    `word 16:int64`;`lo:int128`;`hi:int128`;`word(0xb06eb8+532):int64`;bank]
      CANDIDATE_SNOW_ENCRYPT_HANDSHAKE_WRITER_ABI in
  let retire = SPECL [`sp:int64`;`obj:int64`;`receiver:int64`;`word_join (hi:int128) (lo:int128):int256`;
    `snow_handshake_tag k (word 0) lo hi`] CANDIDATE_NOISE_WRITER_RETIRE_HASH_ENTRY in
  let arg = SPEC_ALL CANDIDATE_NOISE_WRITER_CIPHER_ENTRY_REGS in
  let guard,g = dest_imp(concl nested) in
  let _,args = strip_comb g in
  let s,p = dest_abs(el 1 args) in
  let extra = [mk_abs(s,list_mk_conj(filter (fun x ->
      let h = fst(strip_comb x) in
      h = `aligned_bytes_loaded` || h = `snow_encrypt_return_code` ||
      (is_eq x && can (find_term (fun t -> t = `memory`)) x &&
       not (vfree_in `lo:int128` x || vfree_in `hi:int128` x))) (conjuncts p))),`D:armstate->bool`;
    guard,`inner:bool`] in
  let frame = rand g in
  let entry = vsubst ((frame,`outerframe:armstate->armstate->bool`)::extra)
    `inner /\ aligned 16 sp /\
      ALLPAIRS nonoverlapping [(word_sub sp (word 1040),1040);(sp,400);(obj,32)]
       [(word 0xb06eb8,1364);(word 0xb41e90,12);(word 0x202d38,32);(word 0x202d48,16)] /\
      nonoverlapping (sp,400) (obj,32) /\ nonoverlapping (sp,400) (word_sub sp (word 1040),1040)
      ==> ensures arm
       (\s. D s /\ aligned_bytes_loaded s (word 0xb06eb8) cipher_write_handshake_mc /\
            aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\
            read (memory :> bytes128(word 0x202d38)) s = word 0 /\ read (memory :> bytes128(word 0x202d48)) s = word 0 /\
            read PC s = word(0xb06eb8+488) /\ read SP s = sp /\ read X19 s = state /\ read X20 s = dst /\
            read X21 s = receiver /\ read X22 s = obj /\ read X23 s = word 0xbae4f8 /\
            read X24 s = word_add sp (word 160) /\ read X25 s = word 0xb41e90 /\ read X29 s = word_add sp (word 304) /\
            read (memory :> bytes64(word 0xbae520)) s = word 0xb42330 /\
            read (memory :> bytes256(word_add sp (word 32))) s = word_join (hi:int128) (lo:int128))
       (\s. read PC s = word 0xb0ec5c /\ read X30 s = word(0xb06eb8+596) /\ read SP s = sp /\
            read X19 s = state /\ read X20 s = dst /\ read X29 s = word_add sp (word 304) /\
            C_ARGUMENTS [receiver;word_add sp (word 32);word 32;word_add sp (word 224);word 16] s /\
            read X8 s = word_add sp (word 192) /\ read (memory :> bytes256 obj) s = word 0 /\
            read (memory :> bytes256(word_add sp (word 32))) s = word_join (hi:int128) (lo:int128) /\
            read (memory :> bytes128(word_add sp (word 224))) s = snow_handshake_tag k (word 0) lo hi)
       (outerframe ,, MAYCHANGE [memory :> bytes(word_add sp (word 160),8);memory :> bytes(word_add sp (word 288),8);
                        memory :> bytes(obj,32)])` in
  let halves = prove
   (`word_subword (word_join (h:int128) (l:int128):int256) (0,128) = l /\
     word_subword (word_join (h:int128) (l:int128):int256) (128,128) = h`,
     CONJ_TAC THEN CONV_TAC WORD_BLAST) in
  let rules = [halves;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;NATIVE_CIPHER_SET_IMAGE;
    snow_encrypt_return_code;SNOW_MEMCPY_IMAGE;SNOW_STREAM_BLOCK_IMAGE;SNOW_STREAM_BULK_IMAGE;SNOW_POLY_KEY_IMAGE;
    AEAD_FINAL_CODE_IMAGE `aead_noise_encrypt_mc:byte list` AEAD_NOISE_ENCRYPT_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_detached_encrypt_mc:byte list` AEAD_DETACHED_ENCRYPT_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
    AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC;
    AEAD_FINAL_WRAPPER_IMAGE;AEAD_FINAL_BACKEND_IMAGE;AEAD_PROC_IMAGE;AEAD_POLY_BLOCK_IMAGE;snow_encrypt_writer_regs;C_ARGUMENTS;SOME_FLAGS;ALL;ALLPAIRS;
    WORD_RULE `word_add (word_sub sp (word 608)) (word 608):int64=sp`;
    WORD_RULE `word_add (word_sub sp (word 608)) (word 512):int64=word_sub sp (word 96)`] in
  let norm th = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE rules th) in
  let images = AEAD_FINAL_CODE_IMAGE `cipher_write_handshake_mc:byte list`
    (CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` cipher_write_handshake_mc),[||]) in
  let invoke st th = MP_TAC(REWRITE_RULE[images] (norm th)) THEN
    TRY (ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC]) THEN
    ARM_BIGSTEP_TAC NOISE_WRITER_CIPHER_ENTRY_EXEC st THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(entry,REWRITE_TAC rules THEN CONV_TAC NUM_REDUCE_CONV THEN
    BETA_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (fun h -> if is_eq(concl h) && rhs(concl h)=`word_join (hi:int128) (lo:int128):int256` then
      STRIP_ASSUME_TAC(norm (CONV_RULE(READ_MEMORY_SPLIT_CONV 1 THENC NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) h))
      else failwith "associated data") THEN
    FIRST_ASSUM (fun h -> if fst(strip_comb(concl h)) = `aligned_bytes_loaded` &&
       last(snd(strip_comb(concl h))) = `cipher_write_handshake_mc:byte list` then STRIP_ASSUME_TAC(REWRITE_RULE[images] h)
       else failwith "writer instructions") THEN
    invoke "s1" arg THEN invoke "s2" nested THEN invoke "s3" retire THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
