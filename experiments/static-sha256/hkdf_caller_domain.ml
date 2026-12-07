(* Architectural caller scaffolding may write its stack while the HMAC
   receiver, code images, and constant tables stay available to the callee. *)
let candidate_hkdf_caller_frame =
 `MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(caller,size)]`;;

let candidate_hkdf_caller_regions =
 `[(word 0xb0740c:int64,284);(word 0xb4153c,24);(word 0xb0ec5c,272);(word 0xb4282c,36);
   (word 0xb42750,220);(word 0xb42850,492);(word 0xb8d220,188);(word 0xb8d3b0,128);
   (word 0xb4787c,7880);(word_add receiver (word 32),8);
   (word 0x202d18,16);(word 0x202d28,16);(word 0x200600,16)]`;;

let candidate_hkdf_caller_layout = vsubst [candidate_hkdf_caller_regions,`regions:(int64#num)list`]
 `ALLPAIRS nonoverlapping [(caller:int64,size)] regions`;;

let CANDIDATE_HKDF_CALLER_DOMAIN_STABLE =
  let ro component n =
    let read_at s = list_mk_icomb "read" [component;s] in
    let f = list_mk_comb(candidate_hkdf_caller_frame,[`s:armstate`;`t:armstate`]) in
    SPEC_ALL(prove(mk_imp(mk_conj(vsubst [n,`n:num`] `nonoverlapping (caller:int64,size) (p,n)`,f),
                   mk_eq(read_at `t:armstate`,read_at `s:armstate`)),
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN
      PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC)) in
  let raw = ro `memory :> bytes(p:int64,n)` `n:num`
  and scalar = ro `memory :> bytes64(p:int64)` `8`
  and vector = ro `memory :> bytes128(p:int64)` `16` in
  let lengths = map (fun mc -> CONV_RULE(RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:byte list->num` mc)) [candidate_hmac_mc; clear_bytes_mc;
      candidate_hash_mc;sha256_reset_mc;sha_input_mc;sha_result_mc;
      candidate_memcpy_mc;candidate_memset_mc;candidate_compress_mc] in
  let defs = [candidate_hkdf_hmac_domain;candidate_hmac_value_domain;candidate_hmac_domain;
              candidate_hmac_value_members;MEM;SHA_STREAM_CODE_IMAGE] @ lengths in
  let regions = map dest_pair (dest_list candidate_hkdf_caller_regions) in
  let keep i (p,n) =
    let th = if i < 9 then INST [p,`p:int64`;n,`n:num`] raw
             else INST [p,`p:int64`] (if i = 9 then scalar else vector) in
    MP_TAC th THEN ASM_REWRITE_TAC[] THEN DISCH_TAC in
  let conclusion = vsubst [candidate_hkdf_caller_frame,`frame:armstate->armstate->bool`]
    `!s t. candidate_hkdf_hmac_domain receiver obj s /\ frame s t ==> candidate_hkdf_hmac_domain receiver obj t` in
  GEN_ALL(prove(mk_imp(candidate_hkdf_caller_layout,conclusion),
    REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN REWRITE_TAC defs THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN EVERY (map2 keep (0--(length regions-1)) regions) THEN ASM_REWRITE_TAC[]));;
