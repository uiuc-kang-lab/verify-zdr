(* The digit recoder writes 64 bytes immediately above the 1,280-byte
   table. It also preserves the seed, stack pointer and outer frame. *)
let edwards_scalar_digit_frame=vsubst[`word_add sp (word 1280):int64`,`digits:int64`]edwards_window_frame;;
let CANDIDATE_EDWARDS_SCALAR_WINDOWS_FRAME =
 let th=SPEC_ALL CANDIDATE_EDWARDS_SCALAR_WINDOWS in
 let guard,en=dest_imp(concl th) in let h,a=strip_comb en in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd a;el 1 a;el 2 a;edwards_scalar_digit_frame])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(el 3 a) THEN CONJ_TAC THENL
   [REWRITE_TAC[SOME_FLAGS;GSYM SEQ_ASSOC] THEN SUBSUMED_MAYCHANGE_TAC;MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]]));;
let EDWARDS_SCALAR_WINDOWS_KEEP =
 let frame=edwards_scalar_digit_frame and writes=`[(word_add sp (word 1280):int64,64)]` in
 let s=`s:armstate` in let keep st=list_mk_conj[edwards_scalar_live st;
   list_mk_comb(`edwards_select_table`,[`sp:int64`;`rows:num->num->int64`;st]);mk_eq(mk_icomb(mk_icomb(`read`,`SP`),st),`sp:int64`)] in
 let get=dalek_framed_read frame [SOME_FLAGS] writes and reg=edwards_copy_read_reg frame [SOME_FLAGS] in
 let byte=get `memory :> bytes64 p` `8` and pair=get `memory :> bytes128 p` `16` in
 let apply th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 let row=`word_add sp (word(160*k)):int64` in
 let chunk th j=apply(INST[edwards_select_offset row (8*j),`p:int64`]th) in
 GEN_ALL(prove(mk_imp(`edwards_scalar_table_geometry sp tabsp deep point seed`,
    vsubst[mk_abs(s,keep s),`D:armstate->bool`;frame,`frv:armstate->armstate->bool`]
     `!s t:armstate. D s /\ frv s t ==> D t`),
   BETA_TAC THEN REWRITE_TAC[edwards_scalar_table_geometry;ALL;ALLPAIRS;edwards_scalar_table_live;edwards_scalar_image;
    DALEK_CODE_AS_MEMORY;edwards_scalar_code_length] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   MAP_EVERY(fun r->MP_TAC(reg r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)[`SP`;`X19`;`X20`;`X21`;`X29`] THEN
   apply(INST[`word 0xb47268:int64`,`p:int64`](get `memory :> bytes(p:int64,1556)` `1556`)) THEN
   apply(INST[`seed:int64`,`p:int64`](get `memory :> bytes256 p` `32`)) THEN
   MAP_EVERY(fun(_,j)->apply(INST[edwards_select_offset `sp:int64` j,`p:int64`]byte))edwards_scalar_slots THEN
   ASM_REWRITE_TAC[] THEN REWRITE_TAC[edwards_select_table] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
   MP_TAC(SPEC `k:num`(REWRITE_RULE[edwards_select_table](ASSUME `edwards_select_table sp rows s`))) THEN
   ASM_REWRITE_TAC[edwards_select_table_row] THEN STRIP_TAC THEN
   MAP_EVERY(chunk pair)(map fst edwards_row_chunks) THEN MAP_EVERY(chunk byte)(map fst edwards_row_scalars) THEN
   ASM_REWRITE_TAC[]));;
