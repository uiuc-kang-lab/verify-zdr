(* After Poly1305 key initialization the wrappers wipe its 32-byte key copy.
   Both install counter one in the payload ChaCha state and preserve its key,
   nonce prefix and sequence number. The decryptor takes the received tag
   immediately following the input ciphertext. *)
let aead_payload_counter_one decrypt =
  let mc,exec,start,target,resume,base,live,args =
    if decrypt then
      `aead_noise_decrypt_mc:byte list`,AEAD_NOISE_DECRYPT_EXEC,564,10260,788,132,
      `read X27 s = word_add sp (word 132) /\ read X28 s = word_add sp (word 320) /\
       read X24 s = aad /\ read X22 s = an /\ read X21 s = buf /\ read X20 s = n /\ read X23 s = cipher`,
      `C_ARGUMENTS [word_add sp (word 132);aad;an;buf;n;word_add cipher n] s`
    else
      `aead_noise_encrypt_mc:byte list`,AEAD_NOISE_ENCRYPT_EXEC,536,10068,760,128,
      `read X26 s = word_add sp (word 128) /\ read X23 s = aad /\ read X22 s = an /\
       read X20 s = buf /\ read X19 s = n`,
      `C_ARGUMENTS [word_add sp (word 128);aad;an;buf;n] s /\ read X8 s = word_add sp (word 320)` in
  let sub = [mc,`mc:byte list`;mk_small_numeral start,`start:num`;
    mk_small_numeral target,`target:num`;mk_small_numeral resume,`resume:num`;
    mk_small_numeral(if decrypt then 1156 else 1040),`size:num`;
    mk_abs(`s:armstate`,live),`live:armstate->bool`;mk_abs(`s:armstate`,args),`args:armstate->bool`;
    mk_small_numeral(base+56),`core:num`;mk_small_numeral(base+72),`half0:num`;
    mk_small_numeral(base+88),`half1:num`;mk_small_numeral(base+104),`last:num`] in
  let goal = vsubst sub
    `aligned 16 sp /\ nonoverlapping (sp,512) (word pc,size)
     ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) mc /\ read PC s = word(pc+start) /\ read SP s = sp /\
           read X29 s = word_add sp (word 512) /\ live s /\
           read (memory :> bytes128(word_add sp (word 320))) s = sigma /\
           read (memory :> bytes128(word_add sp (word 336))) s = lo /\
           read (memory :> bytes128(word_add sp (word 352))) s = hi /\
           read (memory :> bytes128(word_add sp (word 368))) s =
             word_join (nonce:int64) (word_join (prefix:int32) (previous:int32):int64))
      (\s. read PC s = word(pc+target) /\ read X30 s = word(pc+resume) /\ args s /\
           read (memory :> bytes128(word_add sp (word core))) s = sigma /\
           read (memory :> bytes128(word_add sp (word half0))) s = lo /\
           read (memory :> bytes128(word_add sp (word half1))) s = hi /\
           read (memory :> bytes128(word_add sp (word last))) s =
             word_join nonce (word_join prefix (word 1:int32):int64) /\
           read (memory :> bytes256(word_add sp (word 464))) s = word 0)
      (MAYCHANGE [PC;X0;X1;X2;X3;X4;X5;X8;X30] ,, MAYCHANGE [Q0;Q1] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,512)])` in
  let half128 = el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)
  and half64 = el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT) in
  let split rule = REWRITE_RULE[rule;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let reduce = NUM_REDUCE_CONV THENC DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV in
  GEN_ALL(prove(goal,
    BETA_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN
    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && is_comb(rhs(concl th)) &&
                            fst(strip_comb(rhs(concl th))) = `word_join:int64->int64->int128`
      then let lo,hi = CONJ_PAIR(CONV_RULE reduce (split half128 th)) in
           ASSUME_TAC hi THEN STRIP_ASSUME_TAC(CONV_RULE reduce (split half64 lo))
      else failwith "last ChaCha state words") THEN
    ARM_STEPS_TAC exec (1--40) THEN
    SUBGOAL_THEN `read (memory :> bytes128(word_add sp (word 368))) s40 =
                     word_join (nonce:int64) (word_join (prefix:int32) (word 1:int32):int64)` ASSUME_TAC THENL
     [REWRITE_TAC[half128;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[half64;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ARM_STEPS_TAC exec (41--56) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_AEAD_ENCRYPT_PAYLOAD_COUNTER_ONE = aead_payload_counter_one false;;
let CANDIDATE_AEAD_DECRYPT_PAYLOAD_COUNTER_ONE = aead_payload_counter_one true;;
