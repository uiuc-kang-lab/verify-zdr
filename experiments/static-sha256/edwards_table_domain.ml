(* The original extended point, linked field parameter and four instruction
   images are live across all seven table additions and the final copy. *)
let edwards_table_domain = new_definition
 `edwards_table_domain pc point q s <=> edwards_table_mul_data pc s /\
   aligned_bytes_loaded s (word 0xb46ff4) candidate_edwards_add_mc /\
   aligned_bytes_loaded s (word 0xb8d220) candidate_edwards_long_memcpy_mc /\
   edwards_completed_at point q s`;;
let edwards_table_work_frame =
 `MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE[memory :> bytes(sp,1888);memory :> bytes(low,576);memory :> bytes(out,1280)]`;;
let edwards_table_writes=`[(sp:int64,1888);(low,576);(out,1280)]`;;
let edwards_table_images=`[(word pc:int64,1260);(word 0xb45f20,664);(word 0xb46ff4,628);(word 0xb8d220,396);(word 0xad4fe8,40);(point,160)]`;;
let EDWARDS_TABLE_DOMAIN_STABLE =
 let same=dalek_framed_read edwards_table_work_frame [] edwards_table_writes in
 let img=same `memory :> bytes(p:int64,n)` `n:num` and cell=same `memory :> bytes64 p` `8` in
 let lengths=map(fun t->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num`t))
   [candidate_edwards_table_mc;candidate_dalek_fieldmul_mc;candidate_edwards_add_mc;candidate_edwards_long_memcpy_mc] in
 let use th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 GEN_ALL(prove(mk_imp(dalek_region_layout edwards_table_writes edwards_table_images,
  vsubst[edwards_table_work_frame,`frame:armstate->armstate->bool`]
   `!s t. edwards_table_domain pc point (x,y,z,w) s /\ frame s t ==> edwards_table_domain pc point (x,y,z,w) t`),
  REWRITE_TAC([ALL;ALLPAIRS;edwards_table_domain;edwards_table_mul_data;edwards_add_leaf_code;edwards_completed_at;DALEK_CODE_AS_MEMORY;
      DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH] @ lengths) THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun pair->let p,n=dest_pair pair in use(INST[p,`p:int64`;n,`n:num`]img))(fst(chop_list 4(dest_list edwards_table_images))) THEN
  MAP_EVERY(fun k->use(INST[edwards_select_offset `word 0xad4fe8:int64` (8*k),`p:int64`]cell)) (0--4) THEN
  MAP_EVERY(fun k->use(INST[edwards_select_offset `point:int64` (8*k),`p:int64`]cell)) (0--19) THEN ASM_REWRITE_TAC[]));;
