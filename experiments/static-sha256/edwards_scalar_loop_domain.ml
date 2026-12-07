(* The lower windows only write the 576-byte leaf stack and the point
   temporaries above the 64-byte signed-digit array. *)
let edwards_scalar_loop_regions =
 `[(word 0xb47268:int64,1556);(word 0xb467b0,568);(word 0xb45f20,664);(word 0xb457d4,400);
   (word 0xb4653c,628);(word 0xb46528,20);(word 0x200510,16);(word 0xb46ff4,628)]`;;
let edwards_scalar_loop_layout = new_definition(vsubst[edwards_scalar_loop_regions,`code:(int64#num)list`]
 `edwards_scalar_loop_layout sp deep <=> aligned 16 (deep:int64) /\ aligned 16 sp /\ word_add deep (word 576)=sp /\
    nonoverlapping(deep,576)(sp,2016) /\ ALLPAIRS nonoverlapping [(deep,576);(sp,2016)] code`);;
let edwards_scalar_loop_frame =
 `MAYCHANGE[X18;X22;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE[memory :> bytes(deep,576);memory :> bytes(word_add sp (word 1344),608)]`;;
let edwards_scalar_group_frame =
 `MAYCHANGE[X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE[memory :> bytes(deep,576);memory :> bytes(word_add sp (word 1344),608)]`;;
let edwards_scalar_loop_data = new_definition
 `edwards_scalar_loop_data sp p digits s <=> edwards_scalar_lookup_data sp (\i. edwards_niels_row(edwards_table_rows p i)) s /\
    edwards_scalar_product_code 0xb47268 s /\ aligned_bytes_loaded s (word 0xb467b0) candidate_edwards_double_mc /\
    edwards_double_leaf_code s /\ aligned_bytes_loaded s (word 0xb46ff4) candidate_edwards_add_mc /\
    read SP s=sp /\ read X20 s=word_add sp (word 1632) /\ read X21 s=word_add sp (word 1792) /\
    read X23 s=word_add sp (word 1280) /\ read X29 s=word_add sp (word 1952) /\
    (!j. j<64 ==> read(memory :> bytes8(word_add sp (word(1280+j)))) s=digits j)`;;
let edwards_scalar_resident_data = new_definition
 `edwards_scalar_resident_data sp p digits s <=> edwards_scalar_lookup_data sp (\i. edwards_niels_row(edwards_table_rows p i)) s /\
    edwards_scalar_product_code 0xb47268 s /\ aligned_bytes_loaded s (word 0xb467b0) candidate_edwards_double_mc /\
    edwards_double_leaf_code s /\ aligned_bytes_loaded s (word 0xb46ff4) candidate_edwards_add_mc /\
    read SP s=sp /\ read X29 s=word_add sp (word 1952) /\
    (!j. j<64 ==> read(memory :> bytes8(word_add sp (word(1280+j)))) s=digits j)`;;
let edwards_scalar_data_stable predicate f regs =
 let writes=`[(deep:int64,576);(word_add sp (word 1344),608)]` in
 let get=dalek_framed_read f dalek_power_abi writes and reg=edwards_copy_read_reg f dalek_power_abi in
 let ins=get `memory :> bytes(p:int64,n)` `n:num` and pair=get `memory :> bytes128 p` `16`
 and lane=get `memory :> bytes64 p` `8` and byte=get `memory :> bytes8 p` `1` in
 let lengths=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc))
  [candidate_edwards_scalar_mul_mc;candidate_edwards_double_mc;candidate_dalek_fieldmul_mc;candidate_dalek_pow2k_mc;
   candidate_edwards_select_mc;candidate_dalek_black_box_mc;candidate_edwards_add_mc] in
 let keep th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 let row=`word_add sp (word(160*k)):int64` in let read th j=keep(INST[edwards_select_offset row (8*j),`p:int64`]th) in
 GEN_ALL(prove(mk_imp(`edwards_scalar_loop_layout sp deep`,vsubst[f,`fr:armstate->armstate->bool`;predicate,`D:armstate->bool`]
  `!s t:armstate. D s /\ fr s t ==> D t`),
  REWRITE_TAC([edwards_scalar_loop_layout;edwards_scalar_loop_data;edwards_scalar_resident_data;ALL;ALLPAIRS;edwards_scalar_lookup_data;
   edwards_select_data;edwards_select_choice_code;edwards_scalar_product_code;edwards_double_leaf_code;edwards_add_leaf_code;DALEK_CODE_AS_MEMORY]@lengths) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun r->MP_TAC(reg r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)regs THEN
  MAP_EVERY(fun(p,n)->keep(INST[p,`p:int64`;n,`n:num`]ins))
   [`word 0xb47268:int64`,`1556`;`word 0xb467b0:int64`,`568`;`word 0xb45f20:int64`,`664`;`word 0xb457d4:int64`,`400`;
    `word 0xb4653c:int64`,`628`;`word 0xb46528:int64`,`20`;`word 0xb46ff4:int64`,`628`] THEN
  keep(INST[`word 0x200510:int64`,`p:int64`]pair) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[edwards_select_table] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun h-> if fst(strip_comb(concl h))=`edwards_select_table` then
     MP_TAC(SPEC `k:num`(REWRITE_RULE[edwards_select_table]h)) else failwith "table") THEN
    ASM_REWRITE_TAC[edwards_select_table_row] THEN STRIP_TAC THEN
    MAP_EVERY(read pair)(map fst edwards_row_chunks) THEN MAP_EVERY(read lane)(map fst edwards_row_scalars) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN keep(INST[`word_add sp (word(1280+j)):int64`,`p:int64`]byte) THEN ASM_SIMP_TAC[]]));;
let EDWARDS_SCALAR_LOOP_DATA_STABLE = edwards_scalar_data_stable `edwards_scalar_loop_data sp point digits`
 edwards_scalar_loop_frame [`SP`;`X20`;`X21`;`X23`;`X29`];;
let edwards_scalar_initial_frame =
 `MAYCHANGE[X18;X20;X21;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE[memory :> bytes(deep,576);memory :> bytes(word_add sp (word 1344),608)]`;;
let EDWARDS_SCALAR_RESIDENT_DATA_STABLE = edwards_scalar_data_stable `edwards_scalar_resident_data sp point digits`
 edwards_scalar_initial_frame [`SP`;`X29`];;
