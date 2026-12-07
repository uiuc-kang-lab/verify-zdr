(* Snow uses the sequence number as the low-to-high eight bytes following
   the four-byte zero nonce prefix.  Key and nonce words are little endian. *)
let snow_chacha_initial = new_definition
 `snow_chacha_initial (key:int256) (nonce:int64) =
    chacha20_ietf_state (\i. word_subword key (32*i,32)) (word 0)
       (\i. if i=0 then word 0 else word_subword nonce (32*(i-1),32))`;;

let SNOW_CHACHA_INITIAL_WORDS = prove
 (`!base key nonce s.
     read (memory :> bytes128 base) s = word 0x6b20657479622d323320646e61707865 /\
     read (memory :> bytes256(word_add base (word 16))) s = key /\
     read (memory :> bytes64(word_add base (word 48))) s = word 0 /\
     read (memory :> bytes64(word_add base (word 56))) s = nonce
     ==> chacha20_words_at base (snow_chacha_initial key nonce) s /\
         read (memory :> bytes32(word_add base (word 48))) s = word 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> MAP_EVERY (fun (n,t) ->
    STRIP_ASSUME_TAC(CONV_RULE(READ_MEMORY_SPLIT_CONV n THENC NUM_REDUCE_CONV THENC
      DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV THENC WORD_REDUCE_CONV) t)) (zip [2;3;1;1] (CONJUNCTS h))) THEN
  REWRITE_TAC[snow_chacha_initial;chacha20_ietf_state;chacha20_words_at] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let SNOW_CHACHA_INITIAL_COUNTER = prove
 (`!key nonce. chacha20_counter (snow_chacha_initial key nonce) = word 0`,
  REWRITE_TAC[snow_chacha_initial;chacha20_ietf_state;chacha20_counter]);;
