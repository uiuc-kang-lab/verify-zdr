(* The 32-byte little-endian RFC output is the exact byte list passed to
   HKDF extract. This conversion also covers zero and 256-bit reduction. *)
let NOISE_WRITER_INPUT_BYTES = prove
 (`!p n s. read (memory :> bytes256 p) s = word n ==>
           read (memory :> bytes(p,32)) s = num_of_bytelist(bytelist_of_num 32 n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `val:int256->num`) THEN
  REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256;
              VAL_WORD;NUM_OF_BYTELIST_OF_NUM] THEN CONV_TAC NUM_REDUCE_CONV);;

let CANDIDATE_NOISE_WRITER_RFC7748_HKDF_INPUT =
  let prefix=SPEC_ALL CANDIDATE_NOISE_WRITER_SHARED_GATE in
  let caller=`word_add ms (word 5120):int64` in
  let extract=REWRITE_RULE[NOISE_DH_WRITE_IMAGE] (SPECL[`0xb06eb8`;caller;`adapter:int64`;`state:int64`]
      CANDIDATE_HKDF_WRITE_EXTRACT_CALL) in
  let layout,e=dest_imp(concl prefix) in let h,a=strip_comb e and _,b=strip_comb(concl extract) in
  let s,p=dest_abs(el 2 b) and nonzero=`~(x25519_rfc7748_value raw peerkey = 0)` in
  let post=mk_abs(s,mk_conj(p,`
    read(memory :> bytes256 state) s=ck /\
    read(memory :> bytes(word_add ms (word 5184),32)) s=num_of_bytelist(bytelist_of_num 32 (x25519_rfc7748_value raw peerkey)) /\
    read(memory :> bytes256(word_add ms (word 5120))) s=word(x25519_rfc7748_value raw (word 9)) /\
    read(memory :> bytes256(word_add ms (word 5152))) s=noise_handshake_public_hash prior (word(x25519_rfc7748_value raw (word 9)))`)) in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let bridge=prove(mk_imp(nonzero,list_mk_comb(h,[hd a;el 2 a;post;el 3 b])),
    REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;C_ARGUMENTS] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(REWRITE_RULE[C_ARGUMENTS](norm extract)) THEN ARM_BIGSTEP_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC "s1" THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NOISE_WRITER_INPUT_BYTES THEN ASM_REWRITE_TAC[]) in
  let guard=mk_conj(layout,nonzero) in let g,n=CONJ_PAIR(ASSUME guard) in
  GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ (MP prefix g) (MP bridge n))));;
