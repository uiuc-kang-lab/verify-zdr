(* During table construction the scalar multiplier's seed, instruction image,
   saved caller registers and input pointers lie outside the constructor frame. *)
let edwards_scalar_table_geometry = new_definition
 `edwards_scalar_table_geometry sp tabsp deep point seed <=>
   edwards_table_geometry 0xb46b08 tabsp deep point sp /\ word_add tabsp (word 1888):int64=sp /\
   ALLPAIRS nonoverlapping [(sp,2016);(tabsp,1888);(deep,576)]
      [(word 0xb47268,1556);(seed,32)] /\
   ALLPAIRS nonoverlapping [(word_add sp (word 1952),64)]
      [(word 0xb46b08,1260);(word 0xb46ff4,628);(word 0xb45f20,664);(word 0xb8d220,396);(word 0xad4fe8,40);(point,160)]`;;
let edwards_scalar_image = new_definition
 `edwards_scalar_image seed (raw:int256) s <=>
   aligned_bytes_loaded s (word 0xb47268) candidate_edwards_scalar_mul_mc /\
   read(memory :> bytes256 seed) s=raw`;;
let edwards_scalar_table_live =
 let s=`s:armstate` in let vs=[`sp:int64`;`seed:int64`;`out:int64`;`raw:int256`] @
   map(fun(n,_)->edwards_saved_register n)edwards_scalar_slots @ [s] in
 let f=mk_var("edwards_scalar_table_live",itlist(fun v t->mk_fun_ty(type_of v)t)vs `:bool`) in
 new_definition(mk_iff(list_mk_comb(f,vs),list_mk_conj[`edwards_scalar_image seed raw s /\
   read X19 s=out /\ read X20 s=seed /\ read X21 s=word_add sp (word 1472) /\ read X29 s=word_add sp (word 1952)`;
   edwards_save_slots edwards_scalar_slots]));;
let edwards_scalar_live s=list_mk_comb(`edwards_scalar_table_live`,[`sp:int64`;`seed:int64`;`out:int64`;`raw:int256`] @
 map(fun(n,_)->edwards_saved_register n)edwards_scalar_slots @ [s]);;
let edwards_scalar_code_length=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_edwards_scalar_mul_mc);;
let EDWARDS_SCALAR_TABLE_LIVE_STABLE =
 let frame=`MAYCHANGE[X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE[memory :> bytes(tabsp,1888);memory :> bytes(deep,576);memory :> bytes(sp,1280)]` and writes=`[(tabsp:int64,1888);(deep,576);(sp,1280)]` in
 let s=`s:armstate` and t=`t:armstate` in let get=dalek_framed_read frame dalek_power_abi writes in
 let reg=edwards_copy_read_reg frame dalek_power_abi and cell=get `memory :> bytes64 p` `8` in
 let offsets=FIRST[NONOVERLAPPING_TAC THEN NO_TAC;
   REWRITE_TAC[GSYM(ASSUME `word_add tabsp (word 1888):int64=sp`);
               GSYM(ASSUME `word_add deep (word 576):int64=tabsp`);WORD_ADD_ASSOC_CONSTS;ARITH] THEN NONOVERLAPPING_TAC] in
 let apply th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN offsets;DISCH_TAC] in
 GEN_ALL(prove(mk_imp(`edwards_scalar_table_geometry sp tabsp deep point seed`,mk_forall(s,mk_forall(t,mk_imp(
  mk_conj(edwards_scalar_live s,list_mk_comb(frame,[s;t])),edwards_scalar_live t)))),
  REWRITE_TAC[edwards_scalar_table_geometry;edwards_table_geometry;ALLPAIRS;ALL;edwards_scalar_table_live;edwards_scalar_image;
    DALEK_CODE_AS_MEMORY;edwards_scalar_code_length] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun r->MP_TAC(reg r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)[`X19`;`X20`;`X21`;`X29`] THEN
  apply(INST[`word 0xb47268:int64`,`p:int64`](get `memory :> bytes(p:int64,1556)` `1556`)) THEN
  apply(INST[`seed:int64`,`p:int64`](get `memory :> bytes256 p` `32`)) THEN
  MAP_EVERY(fun(_,j)->apply(INST[edwards_select_offset `sp:int64` j,`p:int64`]cell))edwards_scalar_slots THEN ASM_REWRITE_TAC[]));;
let EDWARDS_SCALAR_TABLE_PROLOGUE_DATA =
 let frame=rand(snd(dest_imp(concl(SPEC_ALL CANDIDATE_EDWARDS_SCALAR_TABLE_CALL)))) and writes=`[(word_add sp (word 1952):int64,64)]` in
 let get=dalek_framed_read frame [] writes in let cell=get `memory :> bytes64 p` `8` and image=get `memory :> bytes(p:int64,n)` `n:num` in
 let lengths=map(fun data->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num`data))
  [candidate_edwards_table_mc;candidate_dalek_fieldmul_mc;candidate_edwards_add_mc;candidate_edwards_long_memcpy_mc;candidate_edwards_scalar_mul_mc] in
 let apply th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 let pred=`\s. edwards_scalar_image seed raw s /\ edwards_table_domain 0xb46b08 point (x,y,z,w) s` in
 GEN_ALL(prove(mk_imp(`edwards_scalar_table_geometry sp tabsp deep point seed`,
  vsubst[frame,`frame:armstate->armstate->bool`;pred,`D:armstate->bool`] `!s t:armstate. D s /\ frame s t ==> D t`),
  BETA_TAC THEN REWRITE_TAC([edwards_scalar_table_geometry;ALL;ALLPAIRS;edwards_scalar_image;DALEK_CODE_AS_MEMORY;
   edwards_table_domain;edwards_table_mul_data;edwards_add_leaf_code;edwards_completed_at;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH]@lengths) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun pair->let p,n=dest_pair pair in apply(INST[p,`p:int64`;n,`n:num`]image))
   (dest_list `[(word 0xb47268:int64,1556);(word 0xb46b08,1260);(word 0xb45f20,664);(word 0xb46ff4,628);(word 0xb8d220,396)]`) THEN
  apply(INST[`seed:int64`,`p:int64`](get `memory :> bytes256 p` `32`)) THEN
  MAP_EVERY(fun j->apply(INST[edwards_select_offset `word 0xad4fe8:int64` (8*j),`p:int64`]cell))(0--4) THEN
  MAP_EVERY(fun j->apply(INST[edwards_select_offset `point:int64` (8*j),`p:int64`]cell))(0--19) THEN ASM_REWRITE_TAC[]));;
