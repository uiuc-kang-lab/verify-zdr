(* These are the initialized adapter methods and read-only images required by
   HKDF, the cipher, and the final transcript update. The cipher key and both
   transcript values are supplied by execution. *)
let noise_reader_record_domain = new_definition
 `noise_reader_record_domain adapter shaobj cipher s <=>
    candidate_hkdf_hmac_domain adapter shaobj s /\ snow_decrypt_images s /\
    aligned_bytes_loaded s (word 0xb8d220) snow_memcpy_mc /\
    aligned_bytes_loaded s (word 0xb44118) candidate_chacha_block_mc /\
    aligned_bytes_loaded s (word 0xb452e8) candidate_poly_key_mc /\
    aligned_bytes_loaded s (word 0xb06660) cipher_read_handshake_mc /\
    aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\
    read(memory :> bytes64(word_add adapter (word 40))) s=cipher /\
    read(memory :> bytes64(word_add adapter (word 48))) s=word 0xbae4f8 /\
    read(memory :> bytes64(word 0xbae518)) s=word 0xb41e90 /\
    read(memory :> bytes64(word 0xbae528)) s=word 0xb41eac /\
    read(memory :> bytes128(word 0x202d38)) s=word 0 /\
    read(memory :> bytes128(word 0x202d48)) s=word 0 /\
    read(memory :> bytes128(word 0x2002f0)) s=word 0x6b20657479622d323320646e61707865`;;
let noise_reader_record_areas = `[(ms:int64,5776);(obj,64);(shaobj,105);(cipher,32)]`;;
let noise_reader_record_frame =
 `MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
  MAYCHANGE [memory :> bytes(ms,5776);memory :> bytes(obj,64);memory :> bytes(shaobj,105);
             memory :> bytes(cipher,32)]`;;
let noise_reader_record_domain_rewrites =
  let domain=`noise_reader_record_domain adapter shaobj cipher (s:armstate)` in
  let defs=[noise_reader_record_domain;candidate_hkdf_hmac_domain;candidate_hmac_value_domain;
    candidate_hmac_domain;candidate_hmac_value_members;MEM;snow_decrypt_images] in
  let expanded=rhs(concl(REWRITE_CONV defs domain)) in
  let images=find_terms(fun t->let h,a=strip_comb t in h=`aligned_bytes_loaded` && length a=3) expanded in
  let lengths=map(fun t->let mc=last(snd(strip_comb t)) in
    let binding=assoc mc (map (fun th->lhs(concl th),th)
      [candidate_hmac_mc;clear_bytes_mc;candidate_hash_mc;sha256_reset_mc;sha_input_mc;sha_result_mc;
       candidate_memcpy_mc;candidate_memset_mc;candidate_compress_mc;aead_noise_decrypt_mc;
       aead_detached_decrypt_mc;aead_black_box_mc;candidate_poly_block_mc;poly_proc_mc;aead_poly_finalize_mc;
       candidate_poly_final_mc;aead_stream_apply_mc;candidate_chacha_apply_mc;aead_stream_drop_mc;
       snow_memcpy_mc;candidate_chacha_block_mc;candidate_poly_key_mc;cipher_read_handshake_mc;cipher_set_mc]) in
    CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` binding))images in
  let memcpy=TRANS snow_memcpy_mc (SYM candidate_memcpy_mc) in
  defs @ (memcpy::SHA_STREAM_CODE_IMAGE::lengths);;

let NOISE_READER_RECORD_DOMAIN_STABLE =
  let permitted=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let ro=dalek_framed_read noise_reader_record_frame permitted noise_reader_record_areas in
  let by=ro `memory :> bytes(p:int64,n)` `n:num`
  and scalar=ro `memory :> bytes64(p:int64)` `8`
  and vector=ro `memory :> bytes128(p:int64)` `16` in
  let domain=`noise_reader_record_domain adapter shaobj cipher (s:armstate)` in
  let rules=noise_reader_record_domain_rewrites in
  let normalized=rhs(concl(REWRITE_CONV rules domain)) in
  let read t=match strip_comb t with h,[_;_] when is_const h && fst(dest_const h)="read" -> true | _->false in
  let binding t=let c=hd(snd(strip_comb t)) in let h,aa=strip_comb(rand c) in
    match fst(dest_const h),aa with
    | "bytes",[pair]->let p,n=dest_pair pair in pair,INST[p,`p:int64`;n,`n:num`] by
    | "bytes64",[p]->mk_pair(p,`8`),INST[p,`p:int64`] scalar
    | "bytes128",[p]->mk_pair(p,`16`),INST[p,`p:int64`] vector
    | _->failwith "unexpected record input memory component" in
  let cells=map binding(find_terms read normalized) in
  let regions=mk_list(setify(map fst cells),`:int64#num`) in
  let claim=vsubst[noise_reader_record_frame,`R:armstate->armstate->bool`]
    `!s t. noise_reader_record_domain adapter shaobj cipher s /\ R s t
       ==> noise_reader_record_domain adapter shaobj cipher t` in
  GEN_ALL(prove(mk_imp(dalek_region_layout noise_reader_record_areas regions,claim),
    REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN REWRITE_TAC rules THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    EVERY(map(fun (_,th)->MP_TAC th THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC) cells) THEN
    ASM_REWRITE_TAC[]));;
