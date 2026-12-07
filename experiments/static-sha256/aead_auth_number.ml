(* RFC 8439 applies the complete-block Poly1305 recurrence to the two
   16-byte halves of the associated data, then to the LE64 length pair. *)
let NOISE_AEAD_TAG_VALUE = prove
 (`!r h lo hi pad.
    poly1305_r_bound(poly1305_limbvals r) /\ poly1305_h_bound(poly1305_limbvals h)
    ==> val(poly1305_pad_add (poly1305_finish_words
          (poly1305_block r (aead_noise_ad_blocks r h lo hi)
            (word_join (word 0:int64) (word 32:int64)))) pad) =
        (poly1305_reference (poly1305_num(poly1305_limbvals r))
           [lo;hi;word_join (word 0:int64) (word 32:int64)]
           (poly1305_num(poly1305_limbvals h) MOD (2 EXP 130 - 5))
         + val(poly1305_pack pad)) MOD 2 EXP 128`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:int32#int32#int32#int32#int32`;
    `[lo;hi;word_join (word 0:int64) (word 32:int64)]:int128 list`;`h:int32#int32#int32#int32#int32`]
    POLY1305_BLOCKS_MOD) THEN ASM_REWRITE_TAC[poly1305_blocks] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[aead_noise_ad_blocks;POLY1305_TAG_VALUE]);;

let CANDIDATE_AEAD_NOISE_TAG_RFC8439 =
  let raw = SPEC_ALL CANDIDATE_AEAD_NOISE_COMPUTED_TAG_SAVED_LR in
  let layout,body = dest_imp(concl raw) in
  let head,args = strip_comb body in
  let step,pre,post,frame = match args with [a;b;c;d] -> a,b,c,d | _ -> failwith "expected ensures" in
  let s,returned = dest_abs post in
  let bits = find (fun q -> is_eq q && fst(strip_comb(rhs q)) = `poly1305_pad_add`) (conjuncts returned) in
  let math = SPECL [`(r0:int32,r1:int32,r2:int32,r3:int32,r4:int32)`;
                    `(h0:int32,h1:int32,h2:int32,h3:int32,h4:int32)`;`lo:int128`;`hi:int128`;`(p:int32,q:int32,u:int32,t:int32)`]
                   NOISE_AEAD_TAG_VALUE in
  let valid,formula = dest_imp(concl math) in
  let numeric = mk_eq(mk_comb(`val:int128->num`,lhs bits),rhs formula) in
  GEN_ALL(prove(mk_imp(mk_conj(layout,valid),list_mk_comb(head,
                  [step;pre;mk_abs(s,mk_conj(returned,numeric));frame])),
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ENSURES_POSTCONDITION_TAC post THEN
    BETA_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ACCEPT_TAC(MP math (ASSUME valid));
      ACCEPT_TAC(MP raw (ASSUME layout))]));;
