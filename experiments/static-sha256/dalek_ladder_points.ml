(* Translate the ladder's ten machine words to the two five-limb coordinates
   accepted by differential_add_and_double. *)
let dalek_point_x = new_definition
 `dalek_point_x (p:num->int64) i = val(p i)`;;
let dalek_point_z = new_definition
 `dalek_point_z (p:num->int64) i = val(p(5+i))`;;
let dalek_point_words = new_definition
 `dalek_point_words (x,z) i:int64 = if i<5 then word(x i) else word(z(i-5))`;;
let dalek_point_pair_valid = new_definition
 `dalek_point_pair_valid (pq:(num->int64)#(num->int64)) <=>
    !i. i<10 ==> val(FST pq i)<2 EXP 52 /\ val(SND pq i)<2 EXP 52`;;
let dalek_ladder_delta = new_definition
 `dalek_ladder_delta (u:int256) i = val(word_subword u (51*i,51):int64)`;;

let DALEK_PEER_AS_FIELD = prove
 (`!sp u s. dalek_peer_limbs sp u s <=> dalek_field51_at (word_add sp (word 8)) (dalek_ladder_delta u) s`,
  REWRITE_TAC[dalek_peer_limbs;dalek_field51_at;dalek_ladder_delta;WORD_VAL;WORD_ADD_ASSOC_CONSTS]);;

let DALEK_PEER_FIELD_BOUND = prove
 (`!u i. dalek_ladder_delta u i < 2 EXP 52`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dalek_ladder_delta;VAL_WORD_SUBWORD;DIMINDEX_64;ARITH_RULE `MIN 51 64 = 51`] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 51` THEN
  REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV);;

let dalek_native_point_layout off =
 let n = mk_small_numeral in
 let split = vsubst [n off,`off:num`;n(off+40),`upper:num`]
   `!sp p s. dalek_ladder_point sp off p s <=>
     dalek_field51_at (word_add sp (word off)) (dalek_point_x p) s /\
     dalek_field51_at (word_add sp (word upper)) (dalek_point_z p) s`
 and join = vsubst [n off,`off:num`;n(off+40),`upper:num`]
   `!sp x z s. dalek_field51_at (word_add sp (word off)) x s /\
     dalek_field51_at (word_add sp (word upper)) z s ==>
     dalek_ladder_point sp off (dalek_point_words(x,z)) s` in
 let cells = REWRITE_TAC[dalek_ladder_point;dalek_field51_at;dalek_point_x;dalek_point_z;dalek_point_words;WORD_VAL] THEN
   CONV_TAC (ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN
   CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC TAUT in
 prove(split,REPEAT GEN_TAC THEN cells), prove(join,REPEAT GEN_TAC THEN cells);;

let DALEK_LEFT_AS_FIELDS,DALEK_FIELDS_AS_LEFT = dalek_native_point_layout 48;;
let DALEK_RIGHT_AS_FIELDS,DALEK_FIELDS_AS_RIGHT = dalek_native_point_layout 128;;
