(* The 528-byte stack window consists of compression/method scratch followed
   by the 96-byte Hash::hash frame. The two input reads carry the original
   message bytes across reset and both update calls. *)
let candidate_hash_value_layout = new_definition
 `candidate_hash_value_layout (ms:int64) receiver obj out left right (len:int64) <=>
   aligned 16 ms /\ val ms + 528 < 2 EXP 64 /\
   val obj + 105 < 2 EXP 64 /\ val len < 2 EXP 63 /\
   nonoverlapping (ms,528) (obj,105) /\ nonoverlapping (ms,528) (out,32) /\
   nonoverlapping (obj,105) (out,32) /\
   ALLPAIRS nonoverlapping [(ms,528);(obj,105);(out,32)]
      [(word 0xb0ec5c,272);(word 0xb4282c,36);(word 0xb42750,220);(word 0xb42850,492);
       (word 0xb8d220,188);(word 0xb8d3b0,128);(word 0xb4787c,7880);
       (word 0x200600,16);(word 0x202d18,16);(word 0x202d28,16);
       (receiver,40);(left,64);(right,val len)]`;;

let candidate_hash_value_domain = new_definition
 `candidate_hash_value_domain receiver obj left right (len:int64) lmsg rmsg s <=>
    aligned_bytes_loaded s (word 0xb0ec5c) candidate_hash_mc /\
    aligned_bytes_loaded s (word 0xb4282c) sha256_reset_mc /\
    aligned_bytes_loaded s (word 0xb42750) sha_input_mc /\
    aligned_bytes_loaded s (word 0xb42850) sha_result_mc /\
    aligned_bytes_loaded s (word 0xb8d220) candidate_memcpy_mc /\
    aligned_bytes_loaded s (word 0xb8d3b0) candidate_memset_mc /\
    aligned_bytes_loaded s (word 0xb4787c) candidate_compress_mc /\
    read (memory :> bytes128(word 0x200600)) s = word 0xffffffe8fffffff0fffffff800000000 /\
    read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
    read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
    read (memory :> bytes64(word_add receiver (word 32))) s = obj /\
    read (memory :> bytes(left,64)) s = num_of_bytelist lmsg /\
    read (memory :> bytes(right,val len)) s = num_of_bytelist rmsg`;;

let candidate_hash_value_frame =
 `MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X29;X30] ,,
  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [memory :> bytes(word_add ms (word 432),96);memory :> bytes(out,32);
             memory :> bytes(obj,105);memory :> bytes(ms,432)]`;;

let candidate_hash_value_readonly component len =
  let read_at v = list_mk_icomb "read" [component;v] in
  let guard = vsubst [len,`n:num`]
    `ALLPAIRS nonoverlapping
       [(word_add ms (word 432),96);(out,32);(obj,105);(ms,432)] [(p:int64,n)]` in
  GEN_ALL(prove(mk_imp(mk_conj(guard,list_mk_comb(candidate_hash_value_frame,[`s:armstate`;`t:armstate`])),
                       mk_eq(read_at `t:armstate`,read_at `s:armstate`)),
    REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MAYCHANGE;SEQ_ID] THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC));;

let CANDIDATE_HASH_VALUE_DOMAIN_STABLE =
  let numeric = candidate_hash_value_readonly `memory :> bytes(p:int64,n)` `n:num`
  and word64 = candidate_hash_value_readonly `memory :> bytes64(p:int64)` `8`
  and word128 = candidate_hash_value_readonly `memory :> bytes128(p:int64)` `16` in
  let lengths = map (fun mc -> CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` mc))
    [candidate_hash_mc;sha256_reset_mc;sha_input_mc;sha_result_mc;candidate_memcpy_mc;
     candidate_memset_mc;candidate_compress_mc] in
  let keep (asl,w) =
    let cell = rand(rand(rator(lhs w))) in
    let lemma = if rator cell = `bytes:int64#num->((int64->byte),num)component` then
      let p,n = dest_pair(rand cell) in INST [p,`p:int64`;n,`n:num`] (SPEC_ALL numeric)
      else INST [rand cell,`p:int64`]
           (SPEC_ALL (if rator cell = `bytes64:int64->((int64->byte),int64)component` then word64 else word128)) in
    (MP_TAC lemma THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
       DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]) (asl,w) in
  prove(list_mk_forall([ `ms:int64`; `receiver:int64`; `obj:int64`; `out:int64`; `left:int64`;
                          `right:int64`; `len:int64`; `lmsg:byte list`; `rmsg:byte list`],
         vsubst [candidate_hash_value_frame,`frame:armstate->armstate->bool`]
    `candidate_hash_value_layout ms receiver obj out left right len
       ==> !s t. candidate_hash_value_domain receiver obj left right len lmsg rmsg s /\ frame s t
                 ==> candidate_hash_value_domain receiver obj left right len lmsg rmsg t`),
    REPEAT GEN_TAC THEN REWRITE_TAC(candidate_hash_value_layout::candidate_hash_value_domain::
                                   SHA_STREAM_CODE_IMAGE::ALLPAIRS::ALL::lengths) THEN
    STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN keep);;

(* The inner adapter hashes the 64-byte inner pad and the caller's message.
   The outer adapter hashes the outer pad and the 32-byte inner digest. Both
   calls use the lower 528 bytes of the HMAC proof's existing stack window. *)
let CANDIDATE_HMAC_HASH_VALUE_LAYOUTS =
  GEN_ALL(prove(vsubst [candidate_linked_layout,`layout:bool`]
    `layout /\ ALLPAIRS nonoverlapping [(ms,720);(obj,105);(result,32)] [(word 0x200600,16)]
     ==> candidate_hash_value_layout ms receiver obj (word_add ms (word 656))
                                    (word_add ms (word 528)) data len /\
         candidate_hash_value_layout ms receiver obj result
                                    (word_add ms (word 592)) (word_add ms (word 656)) (word 32)`,
    REWRITE_TAC[candidate_hash_value_layout;ALLPAIRS;ALL] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE ASM_ARITH_TAC)));;
