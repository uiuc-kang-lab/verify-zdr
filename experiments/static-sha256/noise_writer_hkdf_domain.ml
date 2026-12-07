(* The writer, its Dalek receiver, and its SHA receiver can all be written
   before extraction. HKDF reads its linked methods, constants and receiver
   pointer at disjoint addresses throughout that prefix. *)
let noise_writer_hkdf_areas = `[(ms:int64,5520);(obj,64);(shaobj,105)]`;;
let noise_writer_hkdf_frame =
 `MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,,
  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
  MAYCHANGE [memory :> bytes(ms,5520);memory :> bytes(obj,64);memory :> bytes(shaobj,105)]`;;

let NOISE_WRITER_HKDF_DOMAIN_STABLE =
  let permitted=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let ro=dalek_framed_read noise_writer_hkdf_frame permitted noise_writer_hkdf_areas in
  let bytes=ro `memory :> bytes(p:int64,n)` `n:num`
  and ptr=ro `memory :> bytes64(p:int64)` `8` and vector=ro `memory :> bytes128(p:int64)` `16` in
  let lengths=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc))
    [candidate_hmac_mc;clear_bytes_mc;candidate_hash_mc;sha256_reset_mc;sha_input_mc;sha_result_mc;
     candidate_memcpy_mc;candidate_memset_mc;candidate_compress_mc] in
  let rules=[candidate_hkdf_hmac_domain;candidate_hmac_value_domain;candidate_hmac_domain;candidate_hmac_value_members;
             MEM;SHA_STREAM_CODE_IMAGE] @ lengths in
  let regions=vsubst[`adapter:int64`,`receiver:int64`] candidate_hkdf_caller_regions in
  let keep i pair=let p,n=dest_pair pair in
    let th=if i<9 then INST[p,`p:int64`;n,`n:num`] bytes else INST[p,`p:int64`] (if i=9 then ptr else vector) in
    MP_TAC th THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC in
  let p=vsubst[noise_writer_hkdf_frame,`R:armstate->armstate->bool`]
    `!s t. candidate_hkdf_hmac_domain adapter shaobj s /\ R s t ==> candidate_hkdf_hmac_domain adapter shaobj t` in
  GEN_ALL(prove(mk_imp(dalek_region_layout noise_writer_hkdf_areas regions,p),
    REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN REWRITE_TAC rules THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN EVERY(map2 keep (0--12) (dest_list regions)) THEN ASM_REWRITE_TAC[]));;
