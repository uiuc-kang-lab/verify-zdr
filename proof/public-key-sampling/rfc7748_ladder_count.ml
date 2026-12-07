(* Transfer the exact uniform byte-pair count to the native proof's fixed-base value. *)
let DALEK_FIXED_BASE_RAW_BYTE_VALUE = prove
 (`!bs:byte list. LENGTH bs=32 ==>
    x25519_rfc7748_value (word(num_of_bytelist bs)) (word 9) = rfcx25519(num_of_bytelist bs,9)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `num_of_bytelist bs < 2 EXP 256` ASSUME_TAC THENL
   [ASM_MESON_TAC[RFC7748_RAW_SEED_ENCODING]; ALL_TAC] THEN
  ASM_SIMP_TAC[DALEK_RFC7748_FIXED_BASE_INTEROP; VAL_WORD; DIMINDEX_256; MOD_LT]);;

let DALEK_TWO_DRAW_BYTE_COLLISION_EVENT = prove
 (`{(a,b) | LENGTH a=32 /\ LENGTH b=32 /\
     bytelist_of_num 32 (x25519_rfc7748_value (word(num_of_bytelist a)) (word 9)) =
     bytelist_of_num 32 (x25519_rfc7748_value (word(num_of_bytelist b)) (word 9))} =
   {(a,b) | LENGTH a=32 /\ LENGTH b=32 /\
     bytelist_of_num 32 (rfcx25519(num_of_bytelist a,9)) =
     bytelist_of_num 32 (rfcx25519(num_of_bytelist b,9))}`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MESON_TAC[DALEK_FIXED_BASE_RAW_BYTE_VALUE]);;

let DALEK_TWO_DRAW_BYTE_COLLISION_PROBABILITY = prove
 (`&(CARD {(a,b) | LENGTH a=32 /\ LENGTH b=32 /\
     bytelist_of_num 32 (x25519_rfc7748_value (word(num_of_bytelist a)) (word 9)) =
     bytelist_of_num 32 (x25519_rfc7748_value (word(num_of_bytelist b)) (word 9))}) /
   &(CARD {(a:byte list,b:byte list) | LENGTH a=32 /\ LENGTH b=32}) =
   &(2 EXP 251 + 27742317777372353535851937790883648493 + 1) / &((2 EXP 251) EXP 2)`,
  REWRITE_TAC[DALEK_TWO_DRAW_BYTE_COLLISION_EVENT; RFC7748_TWO_DRAW_BYTE_COLLISION_PROBABILITY]);;
