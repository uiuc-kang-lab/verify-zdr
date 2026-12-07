let edwards_table_geometry = new_definition
 `edwards_table_geometry pc sp deep point out <=>
   pc=0xb46b08 /\ aligned 16 sp /\ aligned 16 deep /\ word_add deep (word 576):int64=sp /\ aligned 16 out /\
   nonoverlapping(sp,1888)(deep,576) /\ nonoverlapping(out,1280)(sp,1888) /\ nonoverlapping(out,1280)(deep,576) /\
   ALLPAIRS nonoverlapping [(sp,1888);(deep,576);(out,1280)]
     [(word pc,1260);(word 0xb45f20,664);(word 0xb46ff4,628);(word 0xb8d220,396);(word 0xad4fe8,40);(point,160)]`;;
let edwards_table_step_frame =
 `MAYCHANGE[X18;X19;X20;X21;X22;X23;X24;X26;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE[memory :> bytes(deep,576);memory :> bytes(word_add sp (word 1304),480);
     memory :> bytes(word_add sp (word(16+160*(k+1))),160)]`;;
let edwards_table_step_writes =
 `[(deep:int64,576);(word_add sp (word 1304),480);(word_add sp (word(16+160*(k+1))),160)]`;;
let EDWARDS_TABLE_STEP_SUBSUMED =
 GEN_ALL(prove(vsubst[edwards_table_step_frame,`F':armstate->armstate->bool`;
    vsubst[`deep:int64`,`low:int64`]edwards_table_work_frame,`G':armstate->armstate->bool`]
   `k<7 ==> (F':armstate->armstate->bool) subsumed G'`,DISCH_TAC THEN REWRITE_TAC dalek_power_abi THEN SUBSUMED_MAYCHANGE_TAC));;
let EDWARDS_TABLE_PREFIX_STABLE =
 let s=`s:armstate` and t=`t:armstate` in
 let inv st=vsubst[st,s] `edwards_table_prefix sp p (k+1) s` in
 let keep=dalek_framed_read edwards_table_step_frame [] edwards_table_step_writes `memory :> bytes128 p` `16` in
 let slot=`word_add(word_add sp (word(16+160*j)))(word(16*i)):int64` in
 GEN_ALL(prove(mk_imp(`edwards_table_geometry pc sp deep point out /\ k<7`,
  mk_forall(s,mk_forall(t,mk_imp(mk_conj(inv s,list_mk_comb(edwards_table_step_frame,[s;t])),inv t)))),
  REWRITE_TAC[edwards_table_geometry;ALL;ALLPAIRS] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN REWRITE_TAC[edwards_table_prefix;edwards_native_table_row] THEN
  DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(INST[slot,`p:int64`]keep) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]]));;
let edwards_table_live_ctx =
 let s=`s:armstate` in let vs=[`pc:num`;`sp:int64`;`point:int64`;`out:int64`;`p:(num->num)#(num->num)#(num->num)#(num->num)`] @
  map(fun(n,_)->edwards_saved_register n)edwards_table_slots @ [s] in
 let f=mk_var("edwards_table_live_ctx",itlist(fun v t->mk_fun_ty(type_of v)t)vs `:bool`) in
 new_definition(mk_iff(list_mk_comb(f,vs),list_mk_conj[`edwards_table_domain pc point p s`;edwards_table_private s;
  `read SP s=sp /\ read X27 s=word_add sp (word 1464) /\ read X28 s=word_add sp (word 1304)` ]));;
let edwards_table_live term st=list_mk_comb(`edwards_table_live_ctx`,[`pc:num`;`sp:int64`;`point:int64`;`out:int64`;term] @
   map(fun(n,_)->edwards_saved_register n)edwards_table_slots @ [st]);;
let EDWARDS_TABLE_LIVE_STABLE =
 let frame=edwards_table_step_frame and p=`(x,y,z,w):(num->num)#(num->num)#(num->num)#(num->num)` in
 let cell=dalek_framed_read frame [] edwards_table_step_writes `memory :> bytes64 p` `8` in
 let s=`s:armstate` and t=`t:armstate` in let live=edwards_table_live p in
 let guard=`edwards_table_geometry pc sp deep point out /\ k<7` in
 let ctx=ASSUME guard in let domain=INST[`deep:int64`,`low:int64`](SPEC_ALL EDWARDS_TABLE_DOMAIN_STABLE) in
 let layout=MP(prove(mk_imp(guard,fst(dest_imp(concl domain))),REWRITE_TAC[edwards_table_geometry;ALL;ALLPAIRS] THEN MESON_TAC[]))ctx in
 let inv=MP domain layout and sub=REWRITE_RULE[subsumed](MP(SPEC_ALL EDWARDS_TABLE_STEP_SUBSUMED)(CONJUNCT2 ctx)) in
 GEN_ALL(prove(mk_imp(guard,mk_forall(s,mk_forall(t,mk_imp(mk_conj(live s,list_mk_comb(frame,[s;t])),live t)))),
  DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[edwards_table_live_ctx;edwards_table_private_ctx] THEN STRIP_TAC THEN
  ASSUME_TAC(MP(SPECL[s;t]sub)(ASSUME(list_mk_comb(frame,[s;t])))) THEN
  MP_TAC(SPECL[s;t]inv) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC guard THEN REWRITE_TAC[edwards_table_geometry;ALL;ALLPAIRS] THEN STRIP_TAC THEN
  MAP_EVERY(fun r->MP_TAC(edwards_copy_read_reg frame dalek_power_abi r) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
    [`SP`;`X25`;`X27`;`X28`;`X29`] THEN
  MAP_EVERY(fun j->MP_TAC(INST[edwards_select_offset `sp:int64` j,`p:int64`]cell) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC]) (0::8::map snd edwards_table_slots) THEN
  ASM_REWRITE_TAC[]));;
