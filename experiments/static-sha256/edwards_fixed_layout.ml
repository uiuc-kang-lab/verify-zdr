(* Stack offsets from the lowest address used by the fixed-base wrapper:
   576 bytes of table leaves; 1,888 bytes of table locals; 2,016 scalar
   locals; and 384 wrapper locals including its scalar, basepoint and result. *)
let edwards_fixed_regions =
 `[(word 0xb4555c:int64,148);(word 0xb47268,1556);(word 0xb46b08,1260);(word 0xb46ff4,628);
   (word 0xb467b0,568);(word 0xb4653c,628);(word 0xb46528,20);(word 0xb45f20,664);
   (word 0xb457d4,400);(word 0xb8d220,396);(word 0xad4fe8,40);(word 0xad4fc0,32);
   (word 0xad5010,160);(word 0x200510,16);(word 0xb469e8,288);(word 0xb45384,404);(word 0xb45964,376)]`;;
let edwards_fixed_stack = new_definition(vsubst[edwards_fixed_regions,`code:(int64#num)list`]
 `edwards_fixed_stack (bottom:int64) <=> aligned 16 bottom /\ ALLPAIRS nonoverlapping [(bottom,4864)] code`);;
let EDWARDS_FIXED_SCALAR_LAYOUT = prove
 (`!bottom:int64. edwards_fixed_stack bottom ==>
   edwards_scalar_table_geometry (word_add bottom (word 2464)) (word_add bottom (word 576)) bottom
     (word_add bottom (word 4672)) (word_add bottom (word 4480)) /\
   edwards_select_layout 0xb4653c (word_add bottom (word 2240)) (word_add bottom (word 2224)) (word_add bottom (word 2464)) /\
   word_add (word_add bottom (word 2464)) (word 2016)=word_add bottom (word 4480) /\
   word_add (word_add bottom (word 4480)) (word 384)=word_add bottom (word 4864)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_fixed_stack;edwards_scalar_table_geometry;edwards_table_geometry;edwards_select_layout;
    ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  FIRST[FIRST_ASSUM ACCEPT_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC]);;
let EDWARDS_FIXED_PROJECTION_LAYOUT =
 let dst=edwards_select_offset `bottom:int64` in
 let goal=vsubst[`0xb469e8`,`pc:num`;dst 4192,`sp:int64`;dst 3152,`work:int64`;dst 4512,`point:int64`]edwards_projection_geometry in
 let guard=list_mk_conj[`edwards_fixed_stack bottom /\ nonoverlapping(out,32)(bottom,4864)`;
   dalek_region_layout `[(out:int64,32)]` edwards_projection_regions;
   `!i. i<5 ==> z i<2 EXP 52 /\ y i<2 EXP 52`] in
 GEN_ALL(prove(mk_imp(guard,goal),REWRITE_TAC[edwards_fixed_stack;ALL;ALLPAIRS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC]));;
