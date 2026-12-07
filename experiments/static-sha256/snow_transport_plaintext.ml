(* The wordwise fast path and bytewise final block expose the same
   counter-indexed RFC 8439 plaintext byte at every destination offset. *)
let SNOW_OPEN_XOR_BYTE = prove
 (`!a b. !i. i<64 ==> chacha20_stream_block_byte (chacha20_xor a b) i =
     word_xor (chacha20_stream_block_byte a i) (chacha20_stream_block_byte b i)`,
  REWRITE_TAC[FORALL_PAIR_THM;chacha20_xor;chacha20_stream_block_byte] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i DIV 4<16` MP_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SPEC_TAC(`i DIV 4`,`k:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[WORD_SUBWORD_XOR]);;

let SNOW_OPEN_BLOCK_BYTE = prove
 (`!value j. !i. i<64 ==> chacha20_stream_block_byte (snow_open_block value j) i =
                            snow_open_byte value (64*j+i)`,
  let mod8=prove(`!n. word(n MOD 256):byte=word n`,
    MP_TAC(INST_TYPE[`:8`,`:N`] WORD_MOD_SIZE) THEN REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV) in
  let powers=map(fun i->
    let rule=SPEC (mk_small_numeral i)(SPEC `k:num` (SPEC `2` EXP_ADD)) in
    SYM(CONV_RULE(RAND_CONV(RAND_CONV NUM_REDUCE_CONV))rule)) [8;16;24] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN UNDISCH_TAC `i<64` THEN SPEC_TAC(`i:num`,`i:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[snow_open_block;snow_open_row4;LET_DEF;LET_END_DEF;
      chacha20_stream_block_byte;snow_open_word32;snow_open_byte] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  SIMP_TAC[WORD_SUBWORD_WORD;DIMINDEX_32;ARITH] THEN
  REWRITE_TAC[REWRITE_RULE[DIMINDEX_8] (INST_TYPE [`:8`,`:N`] WORD_MOD_SIZE);DIV_DIV;GSYM EXP_ADD;
      LEFT_ADD_DISTRIB;GSYM ADD_ASSOC;ADD_CLAUSES;MULT_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC(mod8::powers) THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[]);;

let snow_open_plaintext_byte = new_definition
 `snow_open_plaintext_byte cipher v i =
   word_xor (snow_open_byte cipher i)
    (chacha20_stream_block_byte (chacha20_block (chacha20_advance (i DIV 64) v)) (i MOD 64))`;;

let SNOW_OPEN_PLAINTEXT_BYTES = prove
 (`!dst n cipher v s.
    (!j. j<n DIV 64 ==> chacha20_words_at (chacha20_bulk_address dst j)
      (chacha20_xor (snow_open_block cipher j) (chacha20_block(chacha20_advance j v))) s) /\
    chacha20_stream_bytes (chacha20_bulk_address dst (n DIV 64)) (n MOD 64)
      (\k. word_xor (snow_open_byte cipher (64*(n DIV 64)+k))
           (chacha20_stream_block_byte (chacha20_block(chacha20_advance (n DIV 64) v)) k)) s
    ==> !i. i<n ==> read(memory :> bytes8(word_add dst (word i)))s=snow_open_plaintext_byte cipher v i`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2(LABEL_TAC "blocks")(LABEL_TAC "tail")) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN MP_TAC(SPEC `n:num` CHACHA20_STREAM_DECOMPOSE) THEN
  MP_TAC(SPEC `i:num` CHACHA20_STREAM_DECOMPOSE) THEN REPEAT STRIP_TAC THEN
  let norm=[chacha20_bulk_address;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;snow_open_plaintext_byte] in
  ASM_CASES_TAC `i DIV 64 < n DIV 64` THENL
   [USE_THEN "blocks" (fun all ->
       let selected=MP (SPEC `i DIV 64` all) (ASSUME `i DIV 64 < n DIV 64`) in
       let bytes=REWRITE_RULE[chacha20_stream_bytes](MATCH_MP CHACHA20_STREAM_BLOCK_BYTES selected) in
       MP_TAC(MP (SPEC `i MOD 64` bytes) (CONJUNCT2(SPEC `i:num` CHACHA20_STREAM_DECOMPOSE)))) THEN
    ASM_SIMP_TAC(SNOW_OPEN_BLOCK_BYTE::SNOW_OPEN_XOR_BYTE::norm);
    SUBGOAL_THEN `i DIV 64=n DIV 64 /\ i MOD 64<n MOD 64` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `64*(n DIV 64)+i MOD 64=i` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    USE_THEN "tail"(MP_TAC o SPEC `i MOD 64` o REWRITE_RULE[chacha20_stream_bytes]) THEN ASM_REWRITE_TAC norm]);;

let CANDIDATE_SNOW_TRANSPORT_OPEN_BYTES =
 let run=SPEC_ALL CANDIDATE_SNOW_TRANSPORT_OPEN in
 let g,e=dest_imp(concl run) in let h,a=strip_comb e in let s,q=dest_abs(el 2 a) in
 let v=`chacha20_ietf_state (\i. word_subword (key:int256) (32*i,32)) (word 1)
                 (\i. if i=0 then word 0 else word_subword (nonce:int64) (32*(i-1),32))` in
 let point=SPECL[`dst:int64`;`len:num`;`cipher:num`;v;s] SNOW_OPEN_PLAINTEXT_BYTES in
 let all,bytes=dest_imp(concl point) in
 let block,tail=dest_conj all in
 let public=rand(concl(REWRITE_CONV[](subst[`T`,block;`T`,tail]q))) in
 let post=mk_abs(s,mk_conj(public,bytes)) in
 GEN_ALL(DISCH g(TAC_PROOF(([],list_mk_comb(h,[hd a;el 1 a;post;el 3 a])),
   MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 a) THEN CONJ_TAC THENL
   [BETA_TAC THEN X_GEN_TAC s THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];MATCH_MP_TAC point THEN ASM_REWRITE_TAC[]];
    ACCEPT_TAC(MP run(ASSUME g))])));;
