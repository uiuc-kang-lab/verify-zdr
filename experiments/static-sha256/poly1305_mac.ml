(* Full-block MAC recurrence for the padded AEAD authentication stream. *)
let poly1305_key_words = new_definition
 `poly1305_key_words raw =
    let k = poly1305_r raw in
     (word_subword k (0,26):int32,word_subword k (26,26):int32,word_subword k (52,26):int32,
      word_subword k (78,26):int32,word_subword k (104,26):int32)`;;

let POLY1305_KEY_WORDS_VALUE = prove
 (`!raw. poly1305_r_bound(poly1305_limbvals(poly1305_key_words raw)) /\
         poly1305_num(poly1305_limbvals(poly1305_key_words raw)) = val(poly1305_r raw)`,
  GEN_TAC THEN REWRITE_TAC[poly1305_key_words;LET_DEF;LET_END_DEF;poly1305_limbvals;poly1305_r_bound] THEN
  REWRITE_TAC[WORD_BLAST `word_subword (m:int128) (104,26):int32 = word_subword m (104,24)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL[`0`;`0`;`0`;`0`;`0`;`poly1305_r raw`] POLY1305_BLOCK_ADD_VALUE) THEN
  REWRITE_TAC[poly1305_num;poly1305_block_add;ADD_CLAUSES;MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun th -> MP_TAC(INST [`poly1305_r raw`,`m:int128`] th)) poly1305_msg_bounds THEN
  ARITH_TAC);;



(* Export the stored multiplier as an integer and establish the invariant
   required by the block routine immediately after key initialization. *)
let CANDIDATE_POLY1305_KEY_MOD =
  let native = SPEC_ALL CANDIDATE_POLY1305_KEY in
  let layout,body = dest_imp(concl native) in
  let head,args = strip_comb body in
  let step,pre,post,frame = match args with [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let s,old = dest_abs post in
  let fields = conjuncts old in
  let memory_limbs start =
    end_itlist (curry mk_pair) (List.map (fun i -> lhs (List.nth fields i)) (start--(start+4))) in
  let r = memory_limbs 2 and h = memory_limbs 7 in
  let counts = vsubst [r,`r:int32#int32#int32#int32#int32`;h,`h:int32#int32#int32#int32#int32`]
    `poly1305_r_bound(poly1305_limbvals r) /\ poly1305_num(poly1305_limbvals r) = val(poly1305_r raw) /\
     poly1305_h_bound(poly1305_limbvals h) /\ poly1305_num(poly1305_limbvals h) = 0` in
  let initial = prove
   (`poly1305_h_bound(poly1305_limbvals (word 0,word 0,word 0,word 0,word 0)) /\
     poly1305_num(poly1305_limbvals (word 0,word 0,word 0,word 0,word 0)) = 0`,
    REWRITE_TAC[poly1305_h_bound;poly1305_limbvals;poly1305_num;VAL_WORD_0] THEN CONV_TAC NUM_REDUCE_CONV) in
  let key = REWRITE_RULE[poly1305_key_words;LET_DEF;LET_END_DEF] (SPEC `raw:int128` POLY1305_KEY_WORDS_VALUE) in
  GEN_ALL(prove(mk_imp(layout,list_mk_comb(head,[step;pre;mk_abs(s,mk_conj(old,counts));frame])),
    DISCH_TAC THEN ENSURES_POSTCONDITION_TAC post THEN BETA_TAC THEN CONJ_TAC THENL
    [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[initial;key];ACCEPT_TAC(MP native (ASSUME layout))]));;

let POLY1305_FULL_BLOCK_MAC = prove
 (`!raw pad blocks. val(poly1305_pad_add
      (poly1305_finish_words(poly1305_blocks (poly1305_key_words raw) blocks
                                            (word 0,word 0,word 0,word 0,word 0))) pad) =
    (poly1305_reference (val(poly1305_r raw)) blocks 0 + val(poly1305_pack pad)) MOD 2 EXP 128`,
  let zero = `(word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32)` in
  let initial = prove(vsubst [zero,`h:int32#int32#int32#int32#int32`]
    `poly1305_h_bound(poly1305_limbvals h) /\ poly1305_num(poly1305_limbvals h) MOD (2 EXP 130 - 5) = 0`,
    REWRITE_TAC[poly1305_limbvals;poly1305_h_bound;poly1305_num;VAL_WORD_0] THEN CONV_TAC NUM_REDUCE_CONV) in
  REPEAT GEN_TAC THEN MP_TAC(SPEC `raw:int128` POLY1305_KEY_WORDS_VALUE) THEN STRIP_TAC THEN
  MP_TAC(SPECL[`poly1305_key_words raw`;`blocks:(int128)list`;
               `(word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32)`] POLY1305_BLOCKS_MOD) THEN
  ASM_REWRITE_TAC[initial] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[POLY1305_TAG_VALUE]);;
(* RFC 8439 section 2.8.2. The ten full blocks comprise the padded AAD,
   padded ciphertext and the two little-endian lengths. The returned bytes
   are 1ae10b594f09e26a7e902ecbd0600691. *)
let POLY1305_RFC8439_AEAD = prove
 (`val(poly1305_pad_add (poly1305_finish_words (poly1305_blocks
       (poly1305_key_words (word 0x8455e9a4557ab609af47b42d252bac7b))
       [word 0xc7c6c5c4c3c2c1c053525150;
        word 0xc27eef53bcaf867bdb608e64348d1ad3;
        word 0xd662ee36a7b5e2a9fe086e2951edada4;
        word 0x8b7292da69fbfa821267a98c5ea4be3d;
        word 0x363bcd7eb6a5d605290b069e0ade711a;
        word 0x581b0928e3ae03988c8b772d7fbddd92;
        word 0xbcd731488b8085559475d6fae424b3fa;
        word 0x4bc6ce8665d276e59d7a4b8ef0def43f;
        word 0x1661;
        word 0x72000000000000000c]
       (word 0,word 0,word 0,word 0,word 0)))
       (word 0x73d6e10a,word 0xebd97510,word 0x7875932a,word 0xff53d53e)) =
     0x910660d0cb2e907e6ae2094f590be11a`,
  REWRITE_TAC[POLY1305_FULL_BLOCK_MAC;poly1305_reference;poly1305_r;poly1305_pack] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;
