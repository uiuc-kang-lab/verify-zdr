(* Connect the literal 128-bit copies in the fixed-base wrapper to the
   radix-51 coordinates accepted by the projection theorem. *)
let edwards_fixed_y = new_definition
 `edwards_fixed_y i = EL i [0x6666666666658;0x4cccccccccccc;0x1999999999999;0x3333333333333;0x6666666666666]`;;
let edwards_fixed_z = new_definition `edwards_fixed_z i = if i=0 then 1 else 0`;;
let EDWARDS_FIXED_COORDINATES =
 let pre=edwards_fixed_base_reads `point:int64` in
 GEN_ALL(prove(mk_imp(pre,`dalek_field51_at (word_add point (word 40)) edwards_fixed_y s /\
                           dalek_field51_at (word_add point (word 80)) edwards_fixed_z s`),
  STRIP_TAC THEN MAP_EVERY MEMORY_SPLIT_TAC (0--1) THEN
  REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;edwards_fixed_y;edwards_fixed_z;WORD_ADD_ASSOC_CONSTS;
   EL;HD;TL;ARITH_RULE `1=SUC 0 /\ 2=SUC 1 /\ 3=SUC 2 /\ 4=SUC 3`] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN ASM_REWRITE_TAC[]));;
let EDWARDS_FIXED_COORDINATES_U = prove
 (`edwards_montgomery_u (dalek_field51_number edwards_fixed_y) (dalek_field51_number edwards_fixed_z) = 9`,
  REWRITE_TAC[dalek_field51_number;edwards_fixed_y;edwards_fixed_z;EL;HD;TL;
    ARITH_RULE `1=SUC 0 /\ 2=SUC 1 /\ 3=SUC 2 /\ 4=SUC 3`] THEN
  REWRITE_TAC[ARITH_RULE `~(SUC n=0)`;dalek_field51_value;edwards_montgomery_u;dalek_rfc_sub;LET_DEF;LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV INVERSE_MOD_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;
