(* The high 384 bits of the 96-byte payload are X, the low 384 bits Y. *)
let SEC1_BE_APPEND = prove
 (`!a b. native_digest_be(APPEND a b) =
            native_digest_be a * 256 EXP LENGTH b + native_digest_be b`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;native_digest_be;LENGTH_APPEND;EXP_ADD] THEN
  CONV_TAC NUM_RING);;

let SEC1_SPLIT_COORDINATES = prove
 (`!xb yb. LENGTH xb=48 /\ LENGTH yb=48 /\ ALL (\b. b<256) xb /\ ALL (\b. b<256) yb ==>
   native_digest_be(APPEND xb yb) DIV (256 EXP 48) = native_digest_be xb /\
   native_digest_be(APPEND xb yb) MOD (256 EXP 48) = native_digest_be yb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC DIVMOD_UNIQ THEN
  ASM_REWRITE_TAC[SEC1_BE_APPEND] THEN
  MP_TAC(SPEC `yb:num list` NATIVE_BE_BOUND) THEN ASM_REWRITE_TAC[]);;

let sec1_unpack = new_definition
 `sec1_unpack w =
    let x = w DIV (256 EXP 48) and y = w MOD (256 EXP 48) in
    if sec1_pair x y then SOME(x,y) else NONE`;;

let SEC1_UNPACK = prove
 (`!w x y. sec1_unpack w = SOME(x,y) <=>
            w = x*(256 EXP 48)+y /\ sec1_pair x y`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[sec1_unpack;LET_DEF;LET_END_DEF] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`w:num`;`256 EXP 48`] DIVISION) THEN REWRITE_TAC[EXP_EQ_0;ARITH] THEN MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `y < 256 EXP 48` ASSUME_TAC THENL
     [UNDISCH_TAC `sec1_pair x y` THEN REWRITE_TAC[sec1_pair] THEN
      MESON_TAC[LT_TRANS;SEC1_P384_CONSTANTS];ALL_TAC] THEN
    ASM_SIMP_TAC[sec1_unpack;LET_DEF;LET_END_DEF;DIV_MULT_ADD;MOD_MULT_ADD;DIV_LT;MOD_LT;EXP_EQ_0;ARITH;ADD_CLAUSES]]);;

let sec1_decode = new_recursive_definition list_RECURSION
 `(sec1_decode [] = NONE) /\
  (sec1_decode (CONS tag rest) =
   if ~ALL (\b. b<256) rest then NONE
   else if (tag=2 \/ tag=3) /\ LENGTH rest=48 then sec1_expand (native_digest_be rest) (tag=3)
   else if tag=4 /\ LENGTH rest=96 then sec1_unpack (native_digest_be rest) else NONE)`;;

(* The spec uses the integer concatenation X*256^48+Y, independently of
   the implementation's DIV and MOD. Infinity has no case in this wire form. *)
let sec1_wire = new_recursive_definition list_RECURSION
 `(sec1_wire [] x y <=> F) /\
  (!tag rest. sec1_wire (CONS tag rest) x y <=>
    ALL (\b. b<256) rest /\
    ((LENGTH rest=48 /\ native_digest_be rest=x /\ tag=(if ODD y then 3 else 2)) \/
     (LENGTH rest=96 /\ tag=4 /\ native_digest_be rest=x*(256 EXP 48)+y)))`;;

let SEC1_DECODE_RELATION = prove
 (`!bs x y. sec1_decode bs = SOME(x,y) <=>
              sec1_wire bs x y /\ SOME(&x,&y) IN group_carrier p384_group`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[sec1_decode;sec1_wire;option_DISTINCT;GSYM SEC1_CURVE] THEN
  MAP_EVERY ASM_CASES_TAC [`ALL (\b. b<256) (t:num list)`;`LENGTH(t:num list)=48`;
                           `LENGTH(t:num list)=96`;`h=2`;`h=3`;`h=4`;`ODD y`] THEN
  ASM_REWRITE_TAC[SEC1_EXPAND;SEC1_UNPACK;option_DISTINCT;ARITH] THEN ASM_ARITH_TAC);;

let SEC1_BOTH_ENCODINGS = prove
 (`!xb yb. LENGTH xb=48 /\ LENGTH yb=48 /\ ALL (\b. b<256) xb /\ ALL (\b. b<256) yb ==>
    let x = native_digest_be xb and y = native_digest_be yb in
    ((sec1_decode (CONS 4 (APPEND xb yb)) = SOME(x,y) <=>
        SOME(&x,&y) IN group_carrier p384_group) /\
     (sec1_decode (CONS (if ODD y then 3 else 2) xb) = SOME(x,y) <=>
        SOME(&x,&y) IN group_carrier p384_group))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SEC1_DECODE_RELATION;sec1_wire;
                  LENGTH_APPEND;ALL_APPEND;SEC1_BE_APPEND;ARITH]);;

let SEC1_RAW_UNIQUE = prove
 (`!bs x y u v.
    sec1_wire bs x y /\ SOME(&x,&y) IN group_carrier p384_group /\
    sec1_wire bs u v /\ SOME(&u,&v) IN group_carrier p384_group ==>
    x = u /\ y = v`,
  MESON_TAC[SEC1_DECODE_RELATION;option_INJ;PAIR_EQ]);;

let sec1_encode_be = new_recursive_definition num_RECURSION
 `(sec1_encode_be 0 v = []) /\
  (sec1_encode_be (SUC n) v = APPEND (sec1_encode_be n (v DIV 256)) [v MOD 256])`;;

let SEC1_BE_ENCODE = prove
 (`!n v. v < 256 EXP n ==>
   LENGTH(sec1_encode_be n v) = n /\ ALL (\b. b < 256) (sec1_encode_be n v) /\
   native_digest_be (sec1_encode_be n v) = v`,
  INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[sec1_encode_be;LENGTH;ALL;native_digest_be;EXP] THEN ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[EXP] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v DIV 256`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RDIV_LT_EQ;ARITH;MULT_AC];ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[sec1_encode_be;SEC1_BE_APPEND;LENGTH_APPEND;LENGTH;ALL_APPEND;ALL;
    native_digest_be;EXP;ARITH;MOD_LT_EQ;ADD1;ADD_CLAUSES;MULT_CLAUSES] THEN
  MP_TAC(SPECL [`v:num`;`256`] DIVISION) THEN REWRITE_TAC[ARITH] THEN ARITH_TAC);;

let SEC1_ALL_FINITE_ROUNDTRIP = prove
 (`!x y. SOME(&x,&y) IN group_carrier p384_group ==>
    let xb=sec1_encode_be 48 x and yb=sec1_encode_be 48 y in
    sec1_decode (CONS 4 (APPEND xb yb)) = SOME(x,y) /\
    sec1_decode (CONS (if ODD y then 3 else 2) xb) = SOME(x,y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x < 256 EXP 48 /\ y < 256 EXP 48` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SOME(&x,&y) IN group_carrier p384_group` THEN
    REWRITE_TAC[GSYM SEC1_CURVE;sec1_pair] THEN MESON_TAC[LT_TRANS;SEC1_P384_CONSTANTS];ALL_TAC] THEN
  MP_TAC(SPECL [`48`;`x:num`] SEC1_BE_ENCODE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`48`;`y:num`] SEC1_BE_ENCODE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`sec1_encode_be 48 x`;`sec1_encode_be 48 y`] SEC1_BOTH_ENCODINGS) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]);;
