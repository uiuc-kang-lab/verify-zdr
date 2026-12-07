(* From the actual three-HMAC entry through Snow's return, with the original
   associated data. The peer supplies the compared tag on the read path. *)
let noise_hkdf_auth writer install operation =
  let stack = `sp:int64` and k = `word(SND(noise_hkdf_sha256 k input)):int256`
  and transcript = `transcript:int256` in
  let add n = mk_comb(mk_comb(`word_add:int64->int64->int64`,stack),
                      mk_comb(`word:num->int64`,mk_small_numeral n))
  and below n = mk_comb(mk_comb(`word_sub:int64->int64->int64`,stack),
                        mk_comb(`word:num->int64`,mk_small_numeral n)) in
  let offset,space,exec,ret = if writer then 32,1120,CIPHER_WRITER_AFTER_HKDF_EXEC,`word(0xb06eb8+532):int64`
                             else 160,1376,CIPHER_READER_AFTER_HKDF_EXEC,`word(0xb06660+844):int64` in
  let norm th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[WORD_RULE `word_add (word_sub p i) i:int64=p`;VAL_WORD_0;READ_MEMORY_BYTES_TRIVIAL] th) in
  let first = norm (INST [below 720,`ms:int64`] (SPEC_ALL install)) in
  let env = [`cipher:int64`,`key:int64`;k,`k:int256`;`word 0:int64`,`nonce:int64`;
             add offset,`ad:int64`;ret,`lr:int64`;
             `word_subword (transcript:int256) (0,128):int128`,`lo:int128`;
             `word_subword (transcript:int256) (128,128):int128`,`hi:int128`] in
  let role = if writer then [below 608,`sp:int64`;add 303,`src:int64`;add 224,`dst:int64`;`word 16:int64`,`cap:int64`]
             else [below 1056,`stack:int64`;add 543,`dst:int64`;add 352,`result:int64`;
                   `word_add msg (word 32):int64`,`cipher:int64`;`word 0:int64`,`cap:int64`;`0`,`before:num`] in
  let last = norm (INST (role @ env) (SPEC_ALL operation)) in
  let first_guard,f = dest_imp(concl first) and last_guard,l = dest_imp(concl last) in
  let head,a = strip_comb f and _,b = strip_comb l in
  let s,pre = dest_abs(el 1 a) and _,snow = dest_abs(el 1 b) in
  let static t = let head,_=strip_comb t in
    head = `aligned_bytes_loaded` || head = `snow_encrypt_return_code` || head = `snow_decrypt_images` ||
    can (find_term(aconv `word 0x2002f0:int64`)) t ||
    (not writer && vfree_in `expected:int128` t) in
  let writable = vsubst [mk_small_numeral space,`size:num`;below 720,`ms:int64`]
    `[(ms:int64,size);(hashobj:int64,105);(cipher:int64,32)]` in
  let images = [snow_encrypt_return_code;snow_decrypt_images;
      AEAD_FINAL_CODE_IMAGE `aead_noise_encrypt_mc:byte list` AEAD_NOISE_ENCRYPT_EXEC;
      AEAD_FINAL_CODE_IMAGE `aead_noise_decrypt_mc:byte list` AEAD_NOISE_DECRYPT_EXEC;SNOW_MEMCPY_IMAGE;SNOW_STREAM_BLOCK_IMAGE;
      SNOW_STREAM_BULK_IMAGE;SNOW_POLY_KEY_IMAGE;AEAD_FINAL_WRAPPER_IMAGE;AEAD_FINAL_BACKEND_IMAGE;
      AEAD_PROC_IMAGE;AEAD_POLY_BLOCK_IMAGE;AEAD_COMPARE_BYTE_IMAGE;AEAD_STREAM_BULK_IMAGE;
      AEAD_FINAL_CODE_IMAGE `aead_detached_encrypt_mc:byte list` AEAD_DETACHED_ENCRYPT_EXEC;
      AEAD_FINAL_CODE_IMAGE `aead_detached_decrypt_mc:byte list` AEAD_DETACHED_DECRYPT_EXEC;
      AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC;
      AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC;
      MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS] in
  let fixed = filter static (conjuncts snow) in
  let expanded = rhs(concl(REWRITE_CONV images (list_mk_conj fixed))) in
  let byte_range t = is_comb t && is_const(rator t) &&
    fst(dest_const(rator t))="bytes" && is_pair(rand t) in
  let ro = map rand (find_terms byte_range expanded) in
  let scalar = if writer then [`(word 0x2002f0:int64,16)`]
    else [`(word 0x2002f0:int64,16)`;`(word_add msg (word 32):int64,16)`] in
  let readonly = mk_list(setify(ro @ scalar),`:int64#num`) in
  let disjoint = list_mk_comb(`ALLPAIRS (nonoverlapping:(int64#num)->(int64#num)->bool)`,[writable;readonly]) in
  let entry=mk_abs(s,list_mk_conj(pre::fixed)) in
  let guard = list_mk_conj[first_guard;last_guard;disjoint] in
  let reach = prove(mk_imp(guard,list_mk_comb(head,[hd a;entry;el 1 b;el 3 a])),
    DISCH_THEN(fun g -> let g1,rest=CONJ_PAIR g in let g2,sep=CONJ_PAIR rest in
      STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] sep) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] g1) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[snow_encrypt_return_layout;snow_decrypt_layout;ALL;ALLPAIRS] g2) THEN
      REWRITE_TAC images THEN ENSURES_INIT_TAC "s0" THEN
      MP_TAC(REWRITE_RULE images (MP first g1)) THEN ARM_BIGSTEP_TAC exec "s1" THEN
      TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      MP_TAC(SPECL [add offset;transcript;`s1:armstate`] NOISE_DH_LANES) THEN
      ASM_REWRITE_TAC[noise_dh_lanes] THEN STRIP_TAC THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH])) in
  let g = ASSUME guard in
  let last_conditions = CONJUNCT1(CONJUNCT2 g) in
  GEN_ALL(DISCH guard (MATCH_MP ENSURES_TRANS (CONJ (MP reach g) (MP last last_conditions))));;

let CANDIDATE_NOISE_WRITER_HKDF_TAG = noise_hkdf_auth true
  CANDIDATE_WRITER_HKDF_KEY_AND_TRANSCRIPT CANDIDATE_SNOW_ENCRYPT_EMPTY_HANDSHAKE_RFC8439;;
let CANDIDATE_NOISE_READER_HKDF_CHECK_TAG = noise_hkdf_auth false
  CANDIDATE_READER_HKDF_KEY_AND_TRANSCRIPT CANDIDATE_SNOW_DECRYPT_MATCH;;
