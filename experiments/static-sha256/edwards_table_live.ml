(* The first table fill touches two private buffers. The original caller's
   saved registers and input/output pointers survive the 134 instructions. *)
let edwards_table_private_ctx =
 let s=`s:armstate` in let vs=[`sp:int64`;`point:int64`;`out:int64`] @ map(fun(n,_)->edwards_saved_register n)edwards_table_slots @ [s] in
 let f=mk_var("edwards_table_private_ctx",itlist(fun v t->mk_fun_ty(type_of v)t)vs `:bool`) in
 new_definition(mk_iff(list_mk_comb(f,vs),list_mk_conj[
  `read X25 s=word_add sp (word 1624) /\ read X29 s=word_add sp (word 1792) /\
    read(memory :> bytes64 sp) s=out /\ read(memory :> bytes64(word_add sp (word 8))) s=point`;
  edwards_save_slots edwards_table_slots]));;
let edwards_table_private s=list_mk_comb(`edwards_table_private_ctx`,[`sp:int64`;`point:int64`;`out:int64`] @
 map(fun(n,_)->edwards_saved_register n)edwards_table_slots @ [s]);;
let EDWARDS_TABLE_INITIAL_PRIVATE =
 let frame=rand(snd(dest_imp(concl(SPEC_ALL CANDIDATE_EDWARDS_TABLE_FILL)))) in
 let areas=`[(word_add sp (word 16):int64,1280);(word_add sp (word 1664),40)]` in
 let cell=dalek_framed_read frame [] areas `memory :> bytes64 p` `8` in
 let at k=INST[edwards_select_offset `sp:int64` k,`p:int64`]cell in
 let s=`s:armstate` and t=`t:armstate` in let inv=mk_forall(s,mk_forall(t,mk_imp(mk_conj(edwards_table_private s,list_mk_comb(frame,[s;t])),edwards_table_private t))) in
 GEN_ALL(prove(inv,REPEAT GEN_TAC THEN REWRITE_TAC[edwards_table_private_ctx] THEN STRIP_TAC THEN
  MAP_EVERY(fun r->MP_TAC(edwards_copy_read_reg frame [] r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)[`X25`;`X29`] THEN
  MAP_EVERY(fun k->MP_TAC(at k) THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC])
    (0::8::map snd edwards_table_slots) THEN ASM_REWRITE_TAC[]));;
let CANDIDATE_EDWARDS_TABLE_INITIAL_LIVE =
 let fst_run=SPEC_ALL CANDIDATE_EDWARDS_TABLE_FIRST_NIELS in let guard,body=dest_imp(concl fst_run) in
 let _,args=strip_comb body in let mid=el 2 args in
 let snd_run=INST[`edwards_niels_row(edwards_niels_limbs(x,y,z,t))`,`row:num->int64`](SPEC_ALL CANDIDATE_EDWARDS_TABLE_FILL) in
 let ctx=ASSUME guard in let raw=MP snd_run (MP(prove(mk_imp(guard,fst(dest_imp(concl snd_run))),
    REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]))ctx) in
 let stable=GENL[`s:armstate`;`t:armstate`](SPEC_ALL EDWARDS_TABLE_INITIAL_PRIVATE) in
 let leaf=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable raw)) in
 let h,r=strip_comb(concl leaf) in let widened=MP(prove(mk_imp(guard,list_mk_comb(h,[hd r;mid;el 2 r;el 3 r])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 r) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[edwards_table_private_ctx;edwards_niels_limbs;edwards_niels_row;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC leaf]))ctx in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS(CONJ(MP fst_run ctx)widened)));;
