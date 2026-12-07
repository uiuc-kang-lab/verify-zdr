(* Couple the last native compression call to the digest emitted by result.
   Block contents may come from the object's buffer or the padding scratch. *)
let SHA_RESULT_COMPRESSED_WORDS =
  let th = SPEC_ALL SHA_RESULT_POSTCOMPRESS_BYTES in
  let state = `v:(int32#int32#int32#int32)#(int32#int32#int32#int32)` in
  let fields = striplist dest_pair (rhs(concl sha256_tuple_shape)) in
  let words = map (fun n -> mk_var(n,`:int32`)) ["a";"b";"c";"d";"e";"f";"g";"h"] in
  let vars = fst(strip_forall(concl SHA_RESULT_POSTCOMPRESS_BYTES)) in
  GENL (subtract vars words @ [state]) (REWRITE_RULE[PAIR] (INST (zip fields words) th));;

let sha256_result_ready = new_definition
 `sha256_result_ready sp obj out fp lr r19 r20 r21 r22 r23 s <=>
    read (memory :> bytes128(word 0x200600)) s = word 0xffffffe8fffffff0fffffff800000000 /\
    read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
    read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
    read SP s = sp /\ read X29 s = word_add sp (word 192) /\ read X19 s = out /\
    read X20 s = word 32 /\ read X21 s = obj /\
    read (memory :> bytes64(word_add sp (word 192))) s = fp /\
    read (memory :> bytes64(word_add sp (word 200))) s = lr /\
    read (memory :> bytes64(word_add sp (word 208))) s = r23 /\
    read (memory :> bytes64(word_add sp (word 224))) s = r22 /\
    read (memory :> bytes64(word_add sp (word 232))) s = r21 /\
    read (memory :> bytes64(word_add sp (word 240))) s = r20 /\
    read (memory :> bytes64(word_add sp (word 248))) s = r19`;;

let CANDIDATE_SHA256_RESULT_BLOCK_BYTES =
  let abi = C_ARGUMENTS::candidate_compress_abi in
  let available = `sha256_result_ready sp obj out fp lr r19 r20 r21 r22 r23 s` in
  let state = `sha256_chain iv input 1` in
  let cut = mk_abs(`s:armstate`, mk_conj(available,`sha256_state_at obj (sha256_chain iv input 1) s`)) in
  let use th =
    MP_TAC(REWRITE_RULE abi th) THEN
    REWRITE_TAC[sha256_result_ready] THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC (map (fun x -> CONJ (fst x) TRUTH)
      [SHA_RESULT_EXEC; CANDIDATE_COMPRESS_EXEC]) "s0" "s1" THEN ASM_REWRITE_TAC[] in
  let go th = MP_TAC th THEN ANTS_TAC THENL
   [REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN
     (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC ORELSE ASM_ARITH_TAC);
    DISCH_THEN use] in
  prove(
   `!pc sp cs obj out data iv input fp lr r19 r20 r21 r22 r23.
      pc = 0xb42850 /\ aligned 16 sp /\ aligned 16 cs /\ word_add cs (word 176) = sp /\
      ALLPAIRS nonoverlapping [(sp,256);(cs,176);(obj,105);(out,32)]
        [(word pc,492);(word(pc+20524),7880);(word 0x200600,16);
         (word 0x202d18,16);(word 0x202d28,16)] /\
      ALLPAIRS nonoverlapping [(sp,256)] [(out,32);(obj,105);(cs,176)] /\
      nonoverlapping (obj,105) (cs,176) /\ nonoverlapping (obj,105) (out,32) /\
      nonoverlapping (data,64) (cs,176)
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word(pc+20524) /\
            aligned_bytes_loaded s (word(pc+20524)) candidate_compress_mc /\
            sha256_result_ready sp obj out fp lr r19 r20 r21 r22 r23 s /\
            C_ARGUMENTS [obj;data;word 1] s /\ read X30 s = word(pc+172) /\
            sha256_state_at obj (sha256_chain iv input 0) s /\ read (memory :> bytes(data,64)) s = input)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 256) /\
            read X29 s = fp /\ read X30 s = lr /\ read X23 s = r23 /\
            read X22 s = r22 /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
            read (memory :> bytes128 obj) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
            read (memory :> bytes128(word_add obj (word 16))) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
            read (memory :> bytes64(word_add obj (word 32))) s = word 0 /\
            read (memory :> bytes8(word_add obj (word 104))) s = word 0 /\
            sha256_digest_at out (sha256_chain iv input 1) s)
       (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(out,32);
                   memory :> bytes(sp,256);memory :> bytes(cs,176)])`,
    REPEAT GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN REWRITE_TAC abi THEN
    ENSURES_SEQUENCE_TAC `pc+172` cut THEN CONJ_TAC THENL
     [go(REWRITE_RULE[ARITH;MULT_CLAUSES] (SPECL [`pc+20524`;`cs:int64`;`obj:int64`;
          `data:int64`;`1`;`word(pc+172):int64`;`iv:num->int32`;`input:num`]
           CANDIDATE_SHA256_COMPRESS_BLOCKS));
      go(INST [state,`v:(int32#int32#int32#int32)#(int32#int32#int32#int32)`]
         (SPEC_ALL SHA_RESULT_COMPRESSED_WORDS))]);;

let sha256_result_layout = new_definition
 `sha256_result_layout pc (sp:int64) cs obj out <=>
     pc = 0xb42850 /\ aligned 16 sp /\ aligned 16 cs /\ word_add cs (word 176) = sp /\
     val obj + 105 < 2 EXP 64 /\
     ALLPAIRS nonoverlapping [(sp,256);(cs,176);(obj,105);(out,32)]
       [(word pc,492);(word(pc+20524),7880);(word(pc+306016),128);
        (word 0x200600,16);(word 0x202d18,16);(word 0x202d28,16)] /\
     ALLPAIRS nonoverlapping [(sp,256)] [(out,32);(obj,105);(cs,176)] /\
     nonoverlapping (obj,105) (cs,176) /\ nonoverlapping (obj,105) (out,32)`;;

let sha256_result_returned = new_definition
 `sha256_result_returned sp obj fp lr r19 r20 r21 r22 r23 s <=>
    read PC s = lr /\ read SP s = word_add sp (word 256) /\
    read X29 s = fp /\ read X30 s = lr /\ read X23 s = r23 /\
    read X22 s = r22 /\ read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19 /\
    read (memory :> bytes128 obj) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
    read (memory :> bytes128(word_add obj (word 16))) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
    read (memory :> bytes64(word_add obj (word 32))) s = word 0 /\
    read (memory :> bytes8(word_add obj (word 104))) s = word 0`;;

let CANDIDATE_SHA256_RESULT_PADDED_BYTES =
  let abi = C_ARGUMENTS::candidate_compress_abi in
  let stable = `sha256_result_ready sp obj out fp lr r19 r20 r21 r22 r23 s /\
                aligned_bytes_loaded s (word(pc+20524)) candidate_compress_mc` in
  let cut n condition = ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n))
       (mk_abs(`s:armstate`,mk_conj(stable,condition))) THEN CONJ_TAC in
  let use th = MP_TAC(REWRITE_RULE abi th) THEN
    REWRITE_TAC[sha256_result_ready;sha256_result_returned;SHA256_MEM_FIELDS;CONJUNCT1 sha256_chain;FST;SND;C_ARGUMENTS] THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC (map (fun x -> CONJ (fst x) TRUTH)
      [SHA_RESULT_EXEC; CANDIDATE_COMPRESS_EXEC]) "s0" "s1" THEN ASM_REWRITE_TAC[] in
  let go th = MP_TAC th THEN ANTS_TAC THENL
    [REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN
       (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC ORELSE ASM_ARITH_TAC);
     DISCH_THEN use] in
  let first = `sha256_chain iv marked 1` in
  let second_iv = `sha256_words (sha256_chain iv marked 1)` in
  let image iv data input = INST [iv,`iv:num->int32`;data,`data:int64`;input,`input:num`]
                                 (SPEC_ALL CANDIDATE_SHA256_RESULT_BLOCK_BYTES) in
  let last data iv input contents =
    let cond = vsubst [data,`data:int64`;iv,`iv:num->int32`;input,`input:num`]
      `C_ARGUMENTS [obj;data;word 1] s /\ read X30 s = word(pc+172) /\
        sha256_state_at obj (sha256_chain iv input 0) s /\
        read (memory :> bytes(data,64)) s = input` in
    cut 20524 (rhs(concl(REWRITE_CONV[SHA256_CHAIN_INITIAL_WORDS] cond))) THENL
      [go contents;go(REWRITE_RULE[SHA256_CHAIN_INITIAL_WORDS] (image iv data input))] in
  prove
   (`!pc sp cs obj out p marked len iv fp lr r19 r20 r21 r22 r23.
      sha256_result_layout pc sp cs obj out
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\
            read PC s = (if p<56 then word(pc+152) else word(pc+108)) /\
            aligned_bytes_loaded s (word(pc+20524)) candidate_compress_mc /\
            sha256_result_ready sp obj out fp lr r19 r20 r21 r22 r23 s /\
            read X22 s = len /\ sha256_state_at obj (sha256_chain iv marked 0) s /\
            read (memory :> bytes(word_add obj (word 40),if p<56 then 56 else 64)) s = marked)
       (\s. sha256_result_returned sp obj fp lr r19 r20 r21 r22 r23 s /\
            sha256_digest_at out (sha256_padded_result iv p marked len) s)
       (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(out,32);
                   memory :> bytes(sp,256);memory :> bytes(cs,176)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[sha256_result_layout;ALL;ALLPAIRS] THEN STRIP_TAC THEN REWRITE_TAC abi THEN
    ASM_CASES_TAC `p < 56` THENL
     [REWRITE_TAC[sha256_padded_result;ASSUME `p < 56`];
      REWRITE_TAC[sha256_padded_result;ASSUME `~(p < 56)`]] THENL
     [last `word_add obj (word 40):int64` `iv:num->int32` `marked + 2 EXP 448 * val(len:int64)`
        (INST [`marked:num`,`prefix:num`] (SPEC_ALL SHA_RESULT_ONE_BLOCK_VALUE));
      cut 20524
       `C_ARGUMENTS [obj;word_add obj (word 40);word 1] s /\ read X30 s = word(pc+128) /\
         read X23 s = word_add sp (word 128) /\ read X22 s = len /\
         sha256_state_at obj (sha256_chain iv marked 0) s /\
         read (memory :> bytes(word_add obj (word 40),64)) s = marked` THENL
       [use(SPEC_ALL SHA_RESULT_FIRST_COMPRESS_CALL);ALL_TAC] THEN
      cut 128 (vsubst [first,`v:(int32#int32#int32#int32)#(int32#int32#int32#int32)`]
       `sha256_state_at obj v s /\ read X23 s = word_add sp (word 128) /\ read X22 s = len`) THENL
       [go(REWRITE_RULE[ARITH;MULT_CLAUSES] (SPECL [`pc+20524`;`cs:int64`;`obj:int64`;
           `word_add obj (word 40):int64`;`1`;`word(pc+128):int64`;`iv:num->int32`;`marked:num`]
           CANDIDATE_SHA256_COMPRESS_BLOCKS));
        last `word_add sp (word 128):int64` second_iv `2 EXP 448 * val(len:int64)`
          (SPEC_ALL SHA_RESULT_SECOND_BLOCK_VALUE)]]);;

(* From the public 32-byte result entry through both padding paths and RET. *)
let CANDIDATE_SHA256_RESULT_DIGEST =
  let marked = `prefix + 128 * 2 EXP (8*p)` in
  let len = `word_bytereverse(word(8*(64*blocks+p))):int64` in
  let padded = INST [marked,`marked:num`;len,`len:int64`]
                    (SPEC_ALL CANDIDATE_SHA256_RESULT_PADDED_BYTES) in
  let mid = el 1 (snd(strip_comb(snd(dest_imp(concl padded))))) in
  prove
   (`!pc sp cs obj out p blocks prefix iv fp lr r19 r20 r21 r22 r23.
      sha256_result_layout pc sp cs obj out /\ p < 64
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) sha_result_mc /\ read PC s = word pc /\
            aligned_bytes_loaded s (word(pc+306016)) candidate_memset_mc /\
            aligned_bytes_loaded s (word(pc+20524)) candidate_compress_mc /\
            read (memory :> bytes128(word 0x200600)) s = word 0xffffffe8fffffff0fffffff800000000 /\
            read (memory :> bytes128(word 0x202d18)) s = word 0xa54ff53a3c6ef372bb67ae856a09e667 /\
            read (memory :> bytes128(word 0x202d28)) s = word 0x5be0cd191f83d9ab9b05688c510e527f /\
            read SP s = word_add sp (word 256) /\ C_ARGUMENTS [obj;out;word 32] s /\
            sha256_state_at obj (sha256_chain iv prefix 0) s /\
            read (memory :> bytes8(word_add obj (word 104))) s = word p /\
            read (memory :> bytes64(word_add obj (word 32))) s = word blocks /\
            read (memory :> bytes(word_add obj (word 40),p)) s = prefix /\
            read X29 s = fp /\ read X30 s = lr /\ read X23 s = r23 /\ read X22 s = r22 /\
            read X21 s = r21 /\ read X20 s = r20 /\ read X19 s = r19)
       (\s. sha256_result_returned sp obj fp lr r19 r20 r21 r22 r23 s /\
            sha256_digest_at out (sha256_padded_result iv p
               (prefix + 128 * 2 EXP(8*p)) (word_bytereverse(word(8*(64*blocks+p))))) s)
       (MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(obj,105);memory :> bytes(out,32);
                   memory :> bytes(sp,256);memory :> bytes(cs,176)])`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC mid THEN
    CONJ_TAC THENL [REWRITE_TAC candidate_compress_abi THEN MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[sha256_result_layout;ALL;ALLPAIRS] o
        check (fun th -> is_comb(concl th) && fst(strip_comb(concl th)) = `sha256_result_layout`)) THEN
      MP_TAC(SPEC_ALL SHA_RESULT_PAD_BUFFER) THEN ANTS_TAC THENL
       [REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN
         (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC ORELSE ASM_ARITH_TAC);ALL_TAC] THEN
      BETA_TAC THEN REWRITE_TAC(sha256_result_ready::SHA256_MEM_FIELDS::(CONJUNCT1 sha256_chain)::
        FST::SND::C_ARGUMENTS::candidate_compress_abi) THEN
      ARM_ENSURES_SUBSUBLEMMA_TAC (map (fun x -> CONJ (fst x) TRUTH)
        [SHA_RESULT_EXEC; CANDIDATE_MEMSET_EXEC; CANDIDATE_COMPRESS_EXEC]) "s0" "s1" THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC padded THEN ASM_REWRITE_TAC[]]);;

(* The incoming chaining words cover prefix. The object buffers tail in its
   original order, and the caller receives the canonical digest of both. *)
let CANDIDATE_SHA256_RESULT_MESSAGE =
  let prefix = `prefix:byte list` and tail = `tail:byte list` in
  let k = `k:num` and iv = `iv:num->int32` in
  let guard = `sha256_result_layout pc sp cs obj out /\
               LENGTH (prefix:byte list) = 64*k /\ LENGTH (tail:byte list) < 64` in
  let premises = CONJUNCTS(ASSUME guard) in
  let reference = MATCH_MP (SPECL [iv;prefix;tail;k] SHA256_MESSAGE_PADDED_RESULT)
                           (CONJ (el 1 premises) (el 2 premises)) in
  let native = INST [`sha256_words (sha256_chain iv (num_of_bytelist prefix) k)`,iv;
                     `LENGTH (tail:byte list)`,`p:num`;`num_of_bytelist tail`,`prefix:num`;
                     k,`blocks:num`] (SPEC_ALL CANDIDATE_SHA256_RESULT_DIGEST) in
  let result = MP native (CONJ (hd premises) (el 2 premises)) in
  GEN_ALL(DISCH guard (REWRITE_RULE[GSYM reference;SHA256_CHAIN_INITIAL_WORDS;SHA256_DIGEST_VALUE] result));;
