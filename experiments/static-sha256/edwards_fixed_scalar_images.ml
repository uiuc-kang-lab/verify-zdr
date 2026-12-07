(* Images consumed before the first scalar group operation, including the
   constructed table's linked 2d field constant and the selector literals. *)
let edwards_fixed_scalar_images = new_definition
 `edwards_fixed_scalar_images s <=> edwards_scalar_lookup_image s /\ edwards_scalar_add_image s /\
    aligned_bytes_loaded s (word 0xb47268) candidate_edwards_scalar_mul_mc /\
    aligned_bytes_loaded s (word 0xb8d220) candidate_edwards_long_memcpy_mc /\ edwards_table_mul_data 0xb46b08 s`;;
let edwards_scalar_entry_reads =
 `[(word 0xb4653c:int64,628);(word 0xb46528,20);(word 0x200510,16);(word 0xad4fc0,16);(word 0xad4fd0,16);
   (word 0xb46ff4,628);(word 0xb45f20,664);(word 0xb47268,1556);(word 0xb8d220,396);(word 0xb46b08,1260);(word 0xad4fe8,40)]`;;
let EDWARDS_FIXED_SCALAR_IMAGES_STABLE =
 let run=SPEC_ALL CANDIDATE_FIXED_BASE_SCALAR_LIVE in let f=rand(snd(dest_imp(concl run))) in
 let writes=`[(sp:int64,384);(seed,32)]` in let get=dalek_framed_read f [] writes in
 let ins=get `memory :> bytes(p:int64,n)` `n:num` and pair=get `memory :> bytes128 p` `16` and lane=get `memory :> bytes64 p` `8` in
 let lengths=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc))
  [candidate_edwards_select_mc;candidate_dalek_black_box_mc;candidate_edwards_add_mc;candidate_dalek_fieldmul_mc;
   candidate_edwards_scalar_mul_mc;candidate_edwards_long_memcpy_mc;candidate_edwards_table_mc] in
 let apply th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 GEN_ALL(prove(mk_imp(dalek_region_layout writes edwards_scalar_entry_reads,vsubst[f,`fr:armstate->armstate->bool`]
  `!s t. edwards_fixed_scalar_images s /\ fr s t ==> edwards_fixed_scalar_images t`),
  REWRITE_TAC([ALL;ALLPAIRS;edwards_fixed_scalar_images;edwards_scalar_lookup_image;edwards_scalar_add_image;edwards_select_choice_code;
   edwards_table_mul_data;edwards_add_leaf_code;DALEK_CODE_AS_MEMORY;DALEK_FIELD51_AT_COMPONENTS]@lengths) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun(p,n)->apply(INST[p,`p:int64`;n,`n:num`]ins))
    [`word 0xb4653c:int64`,`628`;`word 0xb46528:int64`,`20`;`word 0xb46ff4:int64`,`628`;`word 0xb45f20:int64`,`664`;
     `word 0xb47268:int64`,`1556`;`word 0xb8d220:int64`,`396`;`word 0xb46b08:int64`,`1260`] THEN
  MAP_EVERY(fun p->apply(INST[p,`p:int64`]pair))[`word 0x200510:int64`;`word 0xad4fc0:int64`;`word 0xad4fd0:int64`] THEN
  MAP_EVERY(fun i->apply(INST[edwards_select_offset `word 0xad4fe8:int64` (8*i),`p:int64`]lane))(0--4) THEN ASM_REWRITE_TAC[]));;
let EDWARDS_FIXED_CLAMP_LT = prove
 (`!raw. val(dalek_clamped_scalar raw)<2 EXP 255`,
  GEN_TAC THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2(SPEC `raw:int256`DALEK_CLAMPED_ENDPOINTS))) THEN
  MP_TAC(SPEC `dalek_clamped_scalar raw`(INST_TYPE[`:256`,`:N`]MSB_VAL)) THEN
  ASM_REWRITE_TAC[DIMINDEX_256;ARITH_RULE `256-1=255`;NOT_LE]);;
