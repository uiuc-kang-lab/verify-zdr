(* Replace the native limb-level decision with the independently defined
   Poly1305 recurrence, keeping the full entry-to-return machine judgment. *)
let aead_rfc8439_authenticate_return theorem =
  let native = SPEC_ALL theorem in
  let layout,ens = dest_imp(concl native) in
  let post = el 2 (snd(strip_comb ens)) in
  let condition,_ = dest_cond(find_term is_cond post) in
  let tag,expected = dest_eq condition in
  let _,inputs = strip_comb tag in
  let math = REWRITE_RULE[GSYM aead_noise_empty_tag] (SPECL inputs NOISE_AEAD_TAG_VALUE) in
  let bounds,equation = dest_imp(concl math) in
  let numeric = mk_eq(rhs equation,mk_comb(`val:int128->num`,expected)) in
  GEN_ALL(prove(mk_imp(mk_conj(layout,bounds),subst[numeric,condition] ens),
    STRIP_TAC THEN SUBGOAL_THEN (mk_eq(condition,numeric)) (fun th ->
      REWRITE_TAC[GSYM th] THEN MATCH_MP_TAC native THEN ASM_REWRITE_TAC[]) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM VAL_EQ] THEN ASM_SIMP_TAC[math]));;

let CANDIDATE_AEAD_NOISE_RFC8439_AUTHENTICATE_RETURN =
  aead_rfc8439_authenticate_return CANDIDATE_AEAD_NOISE_AUTHENTICATE_RETURN;;

(* A freshly initialized context stores the clamped multiplier as five limbs
   and starts the RFC recurrence at zero. The additive pad stays symbolic. *)
let aead_fresh_key_return theorem =
  let key = REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC_ALL poly1305_key_words) in
  let r = [`r0:int32`;`r1:int32`;`r2:int32`;`r3:int32`;`r4:int32`]
  and h = [`h0:int32`;`h1:int32`;`h2:int32`;`h3:int32`;`h4:int32`] in
  let zero = `(word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32)` in
  let initial = prove(vsubst[zero,`h:int32#int32#int32#int32#int32`]
    `poly1305_h_bound(poly1305_limbvals h) /\ poly1305_num(poly1305_limbvals h) MOD (2 EXP 130 - 5) = 0`,
    REWRITE_TAC[poly1305_h_bound;poly1305_limbvals;poly1305_num;VAL_WORD_0] THEN CONV_TAC NUM_REDUCE_CONV) in
  let native = INST (zip (striplist dest_pair (rhs(concl key))) r @
                     zip (striplist dest_pair zero) h) (SPEC_ALL theorem) in
  GEN_ALL(REWRITE_RULE[GSYM key;POLY1305_KEY_WORDS_VALUE;initial] native);;

let CANDIDATE_AEAD_NOISE_AUTHENTICATE_FRESH_KEY =
  aead_fresh_key_return CANDIDATE_AEAD_NOISE_RFC8439_AUTHENTICATE_RETURN;;
