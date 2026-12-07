(* Preserve the caller's original spill slots while libc copies the eight
   rows from the private stack table to the aligned public destination. *)
let edwards_table_return_ctx =
 let s=`s:armstate` in let vs=[`pc:num`;`sp:int64`] @ map(fun(n,_)->edwards_saved_register n)edwards_table_slots @ [s] in
 let f=mk_var("edwards_table_return_ctx",itlist(fun v t->mk_fun_ty(type_of v)t)vs `:bool`) in
 new_definition(mk_iff(list_mk_comb(f,vs),list_mk_conj[
  `aligned_bytes_loaded s (word pc) candidate_edwards_table_mc /\ read SP s=sp`;edwards_save_slots edwards_table_slots]));;
let edwards_table_ctx s=list_mk_comb(`edwards_table_return_ctx`,[`pc:num`;`sp:int64`] @
   map(fun(n,_)->edwards_saved_register n)edwards_table_slots @ [s]);;
let edwards_table_transfer = new_definition
 `edwards_table_transfer sp f s <=> aligned_bytes_loaded s (word 0xb8d220) candidate_edwards_long_memcpy_mc /\
   edwards_copy_words (word_add sp (word 16)) 160 f s`;;
let edwards_table_received = new_definition
 `edwards_table_received out f s <=> read X0 s=out /\ edwards_copy_words out 160 f s`;;
let EDWARDS_TABLE_COPY_CTX =
 let frame=edwards_copy_all_frame in let frame=vsubst[`out:int64`,`dst:int64`]frame and writes=`[(out:int64,1280)]` in
 let img=dalek_framed_read frame dalek_power_abi writes `memory :> bytes(p:int64,1260)` `1260`
 and cell=dalek_framed_read frame dalek_power_abi writes `memory :> bytes64 p` `8` in
 let n=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_edwards_table_mc) in
 let s=`s:armstate` and t=`t:armstate` in let inv=mk_forall(s,mk_forall(t,mk_imp(mk_conj(edwards_table_ctx s,list_mk_comb(frame,[s;t])),edwards_table_ctx t))) in
 let use th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 GEN_ALL(prove(mk_imp(`nonoverlapping(out:int64,1280)(sp,1888) /\ nonoverlapping(out,1280)(word pc,1260)`,inv),
  STRIP_TAC THEN REWRITE_TAC[edwards_table_return_ctx;DALEK_CODE_AS_MEMORY;n] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(edwards_copy_read_reg frame dalek_power_abi `SP`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  use(INST[`word pc:int64`,`p:int64`]img) THEN MAP_EVERY(fun(_,k)->use(INST[edwards_select_offset `sp:int64` k,`p:int64`]cell)) edwards_table_slots THEN
  ASM_REWRITE_TAC[]));;
let edwards_no_memory frame =
 prove(vsubst[frame,`frame:armstate->armstate->bool`]
  `frame (s:armstate) t ==> read memory t=read memory s`,
  REWRITE_TAC[MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC);;
let EDWARDS_TABLE_COPY_BOOKENDS =
 let ctx=mk_abs(`s:armstate`,mk_conj(edwards_table_ctx `s:armstate`,`edwards_table_transfer sp f s`)) in
 let keep th pred reg=let fr=rand(snd(dest_imp(concl(SPEC_ALL th)))) in
  let spec=vsubst[fr,`frame:armstate->armstate->bool`;pred,`d:armstate->bool`]
   `!s t:armstate. d s /\ frame s t ==> d t` in
  GEN_ALL(prove(spec,REPEAT GEN_TAC THEN BETA_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
   MP_TAC(edwards_no_memory fr) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   MP_TAC(edwards_copy_read_reg fr [] reg) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   REWRITE_TAC[edwards_table_return_ctx;edwards_table_transfer;edwards_table_received;edwards_copy_words;DALEK_CODE_AS_MEMORY;READ_COMPONENT_COMPOSE] THEN
   ASM_REWRITE_TAC[])) in
 keep CANDIDATE_EDWARDS_TABLE_COPY_CALL ctx `SP`,keep CANDIDATE_EDWARDS_TABLE_RET `edwards_table_received out f` `X0`;;
let CANDIDATE_EDWARDS_TABLE_OUTPUT =
 let guard=`pc=0xb46b08 /\ aligned 16 (sp:int64) /\ aligned 16 (out:int64) /\ nonoverlapping(out,1280)(sp,1888) /\
   nonoverlapping(out,1280)(word pc,1260) /\ nonoverlapping(out,1280)(word 0xb8d220,396)` in
 let apply th=MP th(MP(prove(mk_imp(guard,fst(dest_imp(concl th))),STRIP_TAC THEN REPEAT CONJ_TAC THEN
   FIRST[FIRST_ASSUM ACCEPT_TAC;NONOVERLAPPING_TAC]))(ASSUME guard)) in
 let copied=INST[`0xb8d220`,`pc:num`;`word_add sp (word 16):int64`,`src:int64`;
     `out:int64`,`dst:int64`;`word(pc+1228):int64`,`lr:int64`](SPEC_ALL CANDIDATE_EDWARDS_COPY1280_NATIVE) in
 let carry inv run=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ inv run)) in
 let quantified t=GENL [`s:armstate`;`t:armstate`] (SPEC_ALL t) in
 let start=carry(quantified(fst EDWARDS_TABLE_COPY_BOOKENDS))(apply(SPEC_ALL CANDIDATE_EDWARDS_TABLE_COPY_CALL))
 and run=carry(apply(SPEC_ALL EDWARDS_TABLE_COPY_CTX))(apply copied)
 and ret=carry(quantified(snd EDWARDS_TABLE_COPY_BOOKENDS))(apply(SPEC_ALL CANDIDATE_EDWARDS_TABLE_RET)) in
 let adapt p th =let h,r=strip_comb(concl th) in
  MP(prove(mk_imp(guard,list_mk_comb(h,[hd r;p;el 2 r;el 3 r])),
   DISCH_TAC THEN MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 r) THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[edwards_table_return_ctx;edwards_table_transfer;edwards_table_received;edwards_copy_input] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC th]))(ASSUME guard) in
 let join u v=let _,r=strip_comb(concl u) in MATCH_MP ENSURES_TRANS(CONJ u(adapt(el 2 r)v)) in
 let whole=join(join start run)ret in let h,args=strip_comb(concl whole) in let s,p=dest_abs(el 2 args) in
 let post=mk_abs(s,mk_conj(p,`edwards_select_table out (\i j. f(20*i+j)) s`)) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd args;el 1 args;post;el 3 args])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 args) THEN CONJ_TAC THENL
   [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EDWARDS_COPIED_TABLE THEN ASM_MESON_TAC[edwards_table_received];
    ACCEPT_TAC whole]));;
