(* Split at a public byte offset, as in p384_signature::components. *)
let es384_split = new_recursive_definition list_RECURSION
 `(es384_split ([]:num list) n = ([],[])) /\
  (es384_split (CONS h t) n =
    if n=0 then ([],CONS h t)
    else let ab=es384_split t (n-1) in (CONS h (FST ab),SND ab))`;;

let ES384_SPLIT_ZERO = prove
 (`!raw. es384_split raw 0 = ([],raw)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[es384_split]);;

let ES384_SPLIT_APPEND = prove
 (`!rb sb. es384_split (APPEND rb sb) (LENGTH rb) = (rb,sb)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;LENGTH;es384_split;ES384_SPLIT_ZERO;
      NOT_SUC;ARITH_RULE `SUC n - 1 = n`;LET_DEF;LET_END_DEF;FST;SND]);;

let ES384_SPLIT_POSITION = prove
 (`!raw n. n <= LENGTH raw ==>
    LENGTH(FST(es384_split raw n)) = n /\
    APPEND (FST(es384_split raw n)) (SND(es384_split raw n)) = raw`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[LENGTH;LE;es384_split;FST;SND;APPEND];
    INDUCT_TAC THEN ASM_REWRITE_TAC[ES384_SPLIT_ZERO;LENGTH;FST;SND;APPEND;ARITH] THEN
    REWRITE_TAC[LE_SUC;es384_split;NOT_SUC;ARITH_RULE `SUC n - 1 = n`;
      LET_DEF;LET_END_DEF;FST;SND;APPEND;LENGTH;SUC_INJ;CONS_11] THEN ASM_MESON_TAC[]]);;

let raw_es384_status = new_definition
 `raw_es384_status key d sigbytes =
    if LENGTH sigbytes=96 then
      encoded_es384_status key d (FST(es384_split sigbytes 48)) (SND(es384_split sigbytes 48))
    else &0:int`;;

let RAW_ES384_REJECTS_LENGTH = prove
 (`!key d sigbytes. ~(LENGTH sigbytes=96) ==> raw_es384_status key d sigbytes = &0`,
  SIMP_TAC[raw_es384_status]);;

let RAW_ES384_ACCEPTS_IFF = prove
 (`!key d sigbytes. raw_es384_status key d sigbytes = &1 <=>
    ?rb sb. sigbytes = APPEND rb sb /\ encoded_es384_shape d rb sb /\
      ?!q. wire_p384_key key q /\
        ?!K. encoded_signature_witness (SOME(&(FST q),&(SND q))) d rb sb K`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[raw_es384_status] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INT_ARITH `~(&0:int = &1)`;ENCODED_ES384_ACCEPTS_IFF] THEN
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`FST(es384_split sigbytes 48)`;`SND(es384_split sigbytes 48)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_SYM THEN
    MP_TAC(SPECL [`sigbytes:num list`;`48`] ES384_SPLIT_POSITION) THEN ASM_REWRITE_TAC[ARITH] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `rb:num list` (X_CHOOSE_THEN `sb:num list` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `LENGTH(rb:num list)=48 /\ LENGTH(sb:num list)=48` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[encoded_es384_shape];ALL_TAC] THEN
    MP_TAC(SPECL [`rb:num list`;`sb:num list`] ES384_SPLIT_APPEND) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[raw_es384_status;LENGTH_APPEND;ARITH;FST;SND;ENCODED_ES384_ACCEPTS_IFF]]);;
