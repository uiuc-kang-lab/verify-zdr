(* Complete the native basepoint identification with the pinned Edwards25519
   affine generator and its extended-coordinate product T=XY modulo p. *)
let edwards_fixed_x = new_definition
 `edwards_fixed_x i=EL i [0x62d608f25d51a;0x412a4b4f6592a;0x75b7171a4b31d;0x1ff60527118fe;0x216936d3cd6e5]`;;
let edwards_fixed_t = new_definition
 `edwards_fixed_t i=EL i [0x68ab3a5b7dda3;0xeea2a5eadbb;0x2af8df483c27e;0x332b375274732;0x67875f0fd78b7]`;;
let edwards_fixed_point = new_definition
 `edwards_fixed_point=(edwards_fixed_x,edwards_fixed_y,edwards_fixed_z,edwards_fixed_t)`;;
let EDWARDS_FIXED_EXTENDED_POINT =
 let pre=edwards_fixed_base_reads `point:int64` in
 GEN_ALL(prove(mk_imp(pre,`edwards_completed_at point edwards_fixed_point s`),
  STRIP_TAC THEN MAP_EVERY MEMORY_SPLIT_TAC (0--1) THEN REWRITE_TAC[edwards_fixed_point;edwards_completed_at;
   DALEK_FIELD51_AT_COMPONENTS;edwards_fixed_x;edwards_fixed_y;edwards_fixed_z;edwards_fixed_t;WORD_ADD_ASSOC_CONSTS;
   EL;HD;TL;ARITH_RULE `1=SUC 0 /\ 2=SUC 1 /\ 3=SUC 2 /\ 4=SUC 3`] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN ASM_REWRITE_TAC[]));;
let EDWARDS_FIXED_GENERATOR = prove
 (`edwards_table_extended_ok edwards_fixed_point /\
   edwards_coordinates edwards_fixed_point =
    let x=0x216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a and
        y=0x6666666666666666666666666666666666666666666666666666666666666658 in
    (x,y,1,(x*y) MOD (2 EXP 255-19))`,
  REWRITE_TAC[edwards_fixed_point;edwards_table_extended_ok;edwards_coordinates;edwards_fixed_x;
   edwards_fixed_y;edwards_fixed_z;edwards_fixed_t;dalek_field51_residue;dalek_field51_number;dalek_field51_value;
   LET_DEF;LET_END_DEF] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[edwards_fixed_x;edwards_fixed_y;edwards_fixed_z;edwards_fixed_t;
   EL;HD;TL;ARITH_RULE `1=SUC 0 /\ 2=SUC 1 /\ 3=SUC 2 /\ 4=SUC 3`;NOT_SUC] THEN
  CONV_TAC NUM_REDUCE_CONV);;
