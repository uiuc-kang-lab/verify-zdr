(* The high-to-low prefix recurrence used by the executable source. *)
let SIGNING_KEY_PREFIX_BE = prove
 (`!xs digit. native_digest_be(APPEND xs [digit]) = 256*native_digest_be xs + digit`,
  REWRITE_TAC[SEC1_BE_APPEND;native_digest_be;LENGTH;EXP;ARITH] THEN
  CONV_TAC NUM_RING);;

let SIGNING_KEY_SOURCE_COMPRESSED = prove
 (`!tag xb x y. LENGTH xb=48 /\ ALL (\b. b<256) xb /\ (tag=2 \/ tag=3) ==>
   (sec1_decode(CONS tag xb)=SOME(x,y) <=>
    sec1_pair x y /\ x=native_digest_be xb /\ tag=(if ODD y then 3 else 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SEC1_DECODE_RELATION;sec1_wire;GSYM SEC1_CURVE] THEN
  ASM_REWRITE_TAC[ARITH] THEN MESON_TAC[]);;

let SIGNING_KEY_SOURCE_UNCOMPRESSED = prove
 (`!xb yb x y. LENGTH xb=48 /\ LENGTH yb=48 /\ ALL (\b. b<256) xb /\ ALL (\b. b<256) yb ==>
   (sec1_decode(CONS 4 (APPEND xb yb))=SOME(x,y) <=>
    sec1_pair x y /\ x=native_digest_be xb /\ y=native_digest_be yb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`xb:num list`;`yb:num list`] SEC1_SPLIT_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[sec1_decode;LENGTH_APPEND;ALL_APPEND;ARITH;sec1_unpack;LET_DEF;LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ] THEN
  ASM_MESON_TAC[]);;

(* The same integer/low-bit relation produced by the checked byte normalizer. *)
let SIGNING_KEY_CRITERION = prove
 (`!x y u v. sec1_pair x y /\ sec1_pair u v ==>
   ((x=u /\ y MOD 2 = v MOD 2) <=> (x=u /\ y=v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (SPEC `u:num` SEC1_COMPRESSED_UNIQUE) THEN
    ASM_MESON_TAC[ODD_MOD];
    MESON_TAC[]]);;

let signing_key_bytes = new_definition
 `signing_key_bytes x y = CONS (if ODD y then 3 else 2) (sec1_encode_be 48 x)`;;

let SIGNING_KEY_BYTES_DECODE = prove
 (`!x y. SOME(&x,&y) IN group_carrier p384_group ==>
          sec1_decode(signing_key_bytes x y) = SOME(x,y)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`x:num`;`y:num`] SEC1_ALL_FINITE_ROUNDTRIP) THEN
  SIMP_TAC[signing_key_bytes;LET_DEF;LET_END_DEF]);;

let SIGNING_KEY_BYTES_INJECTIVE = prove
 (`!x y u v. SOME(&x,&y) IN group_carrier p384_group /\
             SOME(&u,&v) IN group_carrier p384_group ==>
     (signing_key_bytes x y = signing_key_bytes u v <=> x=u /\ y=v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[SIGNING_KEY_BYTES_DECODE;option_INJ;PAIR_EQ]; MESON_TAC[]]);;

let SIGNING_KEY_255_REJECTS = prove
 (`!payload. sec1_decode(CONS 255 payload) = NONE`,
  GEN_TAC THEN REWRITE_TAC[sec1_decode;ARITH] THEN MESON_TAC[]);;

(* The hypotheses are precisely the source's invalid_image and point_key,
   interpreted through SEC1_DECODE_RELATION. F may be the public verdict
   callback on the decoded key, at a fixed digest and signature. *)
let SIGNING_KEY_OPTION_CASES = prove
 (`!p:(num#num)option. p=NONE \/ ?x y. p=SOME(x,y)`,
  REWRITE_TAC[FORALL_OPTION_THM;FORALL_PAIR_THM] THEN MESON_TAC[]);;

let SIGNING_KEY_DECODE_PRESERVED = prove
 (`!raw normalized.
    (sec1_decode raw = NONE ==> normalized = raw \/ ?bs. normalized = CONS 255 bs) /\
    (!x y. sec1_decode raw = SOME(x,y) ==> sec1_wire normalized x y)
    ==> sec1_decode normalized = sec1_decode raw`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `sec1_decode raw = NONE` THENL
   [ASM_MESON_TAC[SIGNING_KEY_255_REJECTS];
    SUBGOAL_THEN `?x y. sec1_decode raw = SOME(x,y)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SIGNING_KEY_OPTION_CASES]; ASM_MESON_TAC[SEC1_DECODE_RELATION]]]);;

let SIGNING_KEY_OBSERVER = prove
 (`!(f:(num#num)option->A) raw normalized.
    (sec1_decode raw = NONE ==> normalized = raw \/ ?bs. normalized = CONS 255 bs) /\
    (!x y. sec1_decode raw = SOME(x,y) ==> sec1_wire normalized x y)
    ==> f(sec1_decode normalized) = f(sec1_decode raw)`,
  MESON_TAC[SIGNING_KEY_DECODE_PRESERVED]);;
