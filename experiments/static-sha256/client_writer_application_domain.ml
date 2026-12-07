(* RFC 7748 outputs are canonical, so the physical two-lane all-zero test
   also tests the mathematical Montgomery coordinate for equality to zero. *)
let CLIENT_GATE_RFC7748_ZERO = prove
 (`!seed peer. (word(x25519_rfc7748_value seed peer):int256)=word 0 <=>
               x25519_rfc7748_value seed peer=0`,
  REPEAT GEN_TAC THEN SUBGOAL_THEN `x25519_rfc7748_value seed peer < 2 EXP 256` ASSUME_TAC THENL
   [REWRITE_TAC[x25519_rfc7748_value] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN TRY(CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 255 - 19` THEN
    REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    EQ_TAC THENL [DISCH_THEN(MP_TAC o AP_TERM `val:int256->num`) THEN
      ASM_SIMP_TAC[VAL_WORD;VAL_WORD_0;DIMINDEX_256;MOD_LT];SIMP_TAC[]]]);;

let CLIENT_WRITER_GATE_HALVES = prove
 (`!w:int256.
    word_join (word_subword w (128,128):int128) (word_subword w (0,128):int128) = w /\
    ((word_subword w (0,128):int128)=word 0 /\ (word_subword w (128,128):int128)=word 0 <=> w=word 0)`,
  GEN_TAC THEN SUBGOAL_THEN
   `word_join (word_subword (w:int256) (128,128):int128) (word_subword w (0,128):int128)=w` ASSUME_TAC THENL
   [CONV_TAC WORD_BLAST; ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN UNDISCH_TAC
       `word_join (word_subword (w:int256) (128,128):int128) (word_subword w (0,128):int128)=w` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[WORD_SUBWORD_0]]]);;


let client_writer_application_domain = new_definition
 `client_writer_application_domain adapter shaobj cipher s <=>
    aligned_bytes_loaded s (word 0x384cb4) client_hkdf_mc /\ client_hmac_domain adapter shaobj s /\
    aligned_bytes_loaded s (word 0x3849a4) client_noise_writer_mc /\ aligned_bytes_loaded s (word 0x382790) client_noise_drop_mc /\
    client_seal_domain adapter cipher s /\ client_snow_encrypt_return_code s /\
    aligned_bytes_loaded s (word 0x56c2f0) candidate_memcpy_mc /\ aligned_bytes_loaded s (word 0x5167b0) candidate_chacha_block_mc /\
    aligned_bytes_loaded s (word 0x517c68) candidate_poly_key_mc /\
    read(memory :> bytes128(word 0x201200)) s=word 0x6b20657479622d323320646e61707865 /\
    read(memory :> bytes128(word 0x201920)) s=noise_dh_mask`;;
let client_writer_application_areas=`[(ms:int64,5488);(obj,64);(shaobj,105)]`;;
let client_writer_application_frame=
 `MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
  MAYCHANGE [Q8;Q9;Q10;Q11;Q12;Q13;Q14;Q15] ,,
  MAYCHANGE [memory :> bytes(ms,5488);memory :> bytes(obj,64);memory :> bytes(shaobj,105)]`;;
let client_writer_application_rewrites =
 [client_writer_application_domain;client_hmac_domain;client_initial_sha_domain;client_seal_domain;client_snow_encrypt_return_code;SHA_STREAM_CODE_IMAGE] @ map fst
 [CLIENT_HKDF_EXEC;CLIENT_HMAC_EXEC;CLIENT_WIPE_EXEC;CLIENT_CLEAR_BYTES_EXEC;CLIENT_NOISE_WRITER_EXEC;CLIENT_NOISE_DROP_EXEC;
  CLIENT_WRITER_SEAL_EXEC;CLIENT_SNOW_CIPHER_SET_EXEC;CLIENT_SNOW_ENCRYPT_EXEC;CLIENT_AEAD_DETACHED_ENCRYPT_EXEC;
  CANDIDATE_POLY_BLOCK_EXEC;POLY_PROC_EXEC;AEAD_POLY_FINALIZE_EXEC;CANDIDATE_POLY_FINAL_EXEC;CLIENT_AEAD_STREAM_START_EXEC;
  CANDIDATE_CHACHA_BULK_OUTPUT_EXEC;AEAD_STREAM_DROP_EXEC;CANDIDATE_CHACHA_SAVE_EXEC;CANDIDATE_POLY_KEY_EXEC;
  CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;CANDIDATE_COMPRESS_EXEC;
  CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC];;

let CLIENT_WRITER_APPLICATION_DOMAIN_STABLE =
  let permitted=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
    MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let ro=dalek_framed_read client_writer_application_frame permitted client_writer_application_areas in
  let by=ro `memory :> bytes(p:int64,n)` `n:num`
  and scalar=ro `memory :> bytes64(p:int64)` `8`
  and vector=ro `memory :> bytes128(p:int64)` `16` in
  let domain=`client_writer_application_domain adapter shaobj cipher (s:armstate)` in
  let rules=client_writer_application_rewrites in
  let normalized=rhs(concl(REWRITE_CONV rules domain)) in
  let read t=match strip_comb t with h,[_;_] when is_const h && fst(dest_const h)="read" -> true | _->false in
  let hugero=ro `memory :> bytes256(p:int64)` `32` in
  let binding t=let c=hd(snd(strip_comb t)) in let h,aa=strip_comb(rand c) in
    match fst(dest_const h),aa with
    | "bytes",[pair]->let p,n=dest_pair pair in pair,INST[p,`p:int64`;n,`n:num`] by
    | "bytes64",[p]->mk_pair(p,`8`),INST[p,`p:int64`] scalar
    | "bytes128",[p]->mk_pair(p,`16`),INST[p,`p:int64`] vector
    | "bytes256",[p]->mk_pair(p,`32`),INST[p,`p:int64`] hugero
    | _->failwith "unexpected record input memory component" in
  let cells=map binding(find_terms read normalized) in
  let regions=mk_list(setify(map fst cells),`:int64#num`) in
  let claim=vsubst[client_writer_application_frame,`R:armstate->armstate->bool`]
    `!s t. client_writer_application_domain adapter shaobj cipher s /\ R s t
       ==> client_writer_application_domain adapter shaobj cipher t` in
  GEN_ALL(prove(mk_imp(dalek_region_layout client_writer_application_areas regions,claim),
    REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN REWRITE_TAC rules THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    EVERY(map(fun (_,th)->MP_TAC th THEN ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN DISCH_TAC) cells) THEN
    ASM_REWRITE_TAC[]));;
