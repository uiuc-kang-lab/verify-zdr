(* Once the scalar multiplication returns its extended point, the wrapper
   projects the actual Y and Z fields, serializes Montgomery u to 32 bytes
   and restores the saved outer frame. *)
let CANDIDATE_FIXED_BASE_PROJECTED_RETURN =
 let s=`s:armstate` and loc=`0xb4555c` in
 let entry=INST[loc,`pc:num`](SPEC_ALL CANDIDATE_FIXED_BASE_TO_MONT) and
  ret=INST[loc,`pc:num`](SPEC_ALL CANDIDATE_FIXED_BASE_RET) in
 let projection=INST[`0xb469e8`,`pc:num`;`projsp:int64`,`sp:int64`;`word_add sp (word 32):int64`,`point:int64`;
    `word(0xb4555c+132):int64`,`lr:int64`](SPEC_ALL CANDIDATE_EDWARDS_TO_MONTGOMERY_ABI) in
 let g,en=dest_imp(concl projection) in let h,pp=strip_comb en and _,e=strip_comb(concl entry) and _,rr=strip_comb(snd(dest_imp(concl ret))) in
 let writes=`[(projsp:int64,288);(work,1040);(out,32)]` and targets=`[(word 0xb4555c:int64,148);(word_add sp (word 352),32)]` in
 let layout=dalek_region_layout writes targets in
 let guard=list_mk_conj[g;`aligned 16 sp /\ word_add projsp (word 288):int64=sp`;layout] in
 let ctx=ASSUME guard in let g0,go=CONJ_PAIR ctx in let geom,sep=CONJ_PAIR go in
 let keep t=not(is_eq t && try let f,a=strip_comb(lhs t) in f=`read:(armstate,int64)component->armstate->int64` &&
     mem(hd a)[`PC`;`SP`;`X0`;`X8`;`X30`] with Failure _->false) in
 let rawdata p=filter keep(conjuncts(snd(dest_abs p))) in
 let saves=mk_abs(s,list_mk_conj(rawdata(el 1 rr))) in
 let data=mk_abs(s,list_mk_conj(rawdata(el 1 pp) @ rawdata(el 1 rr) @ [`read SP s=sp`])) in
 let stable fr p=vsubst[fr,`frame:armstate->armstate->bool`;p,`D:armstate->bool`]
  `!s t:armstate. D s /\ frame s t ==> D t` in
 let fr=el 3 e in let start=prove(stable fr data,BETA_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
   MP_TAC(edwards_no_memory fr) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   MP_TAC(edwards_copy_read_reg fr [] `SP`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   REWRITE_TAC[edwards_projection_code;DALEK_FIELD51_AT_COMPONENTS;DALEK_CODE_AS_MEMORY;READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[]) in
 let pf=el 3 pp in let get=dalek_framed_read pf dalek_power_abi writes in
 let size=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_fixed_base_mc) in
 let keep th=MP_TAC th THEN ANTS_TAC THENL[ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_TAC] in
 let save=MP(prove(mk_imp(layout,stable pf saves),BETA_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;DALEK_CODE_AS_MEMORY;size] THEN STRIP_TAC THEN
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   keep(INST[`word 0xb4555c:int64`,`p:int64`](get `memory :> bytes(p:int64,148)` `148`)) THEN
   MAP_EVERY(fun j->keep(INST[edwards_select_offset `sp:int64` j,`p:int64`](get `memory :> bytes64 p` `8`)))[352;360;368;376] THEN
   ASM_REWRITE_TAC[]))sep in
 let rawout=`\s. read(memory :> bytes(out,32)) s=edwards_montgomery_u(dalek_field51_number y)(dalek_field51_number z)` in
 let done_=prove(stable(el 3 rr)rawout,BETA_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    MP_TAC(edwards_no_memory(el 3 rr)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[]) in
 let frame keep th=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ keep th)) in
 let first=frame start entry and middle=frame save(MP projection g0) and last=frame done_(MP ret(CONJUNCT1 geom)) in
 let next a b=let _,l=strip_comb(concl a) and _,r=strip_comb(concl b) in
   let adapt=MP(prove(mk_imp(guard,list_mk_comb(h,[hd l;el 2 l;el 2 r;el 3 r])),DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 r) THEN CONJ_TAC THENL
    [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN MP_TAC geom THEN STRIP_TAC THEN
     ASM_REWRITE_TAC[ARITH];ACCEPT_TAC b]))ctx in
   MATCH_MP ENSURES_TRANS(CONJ a adapt) in
 GEN_ALL(DISCH guard(next(next first middle)last));;
(* Snow moves this same 32-byte value with its linked fixed-size copy. *)
let CANDIDATE_FIXED_BASE_PROJECTED_WORD =
 let th=SPEC_ALL CANDIDATE_FIXED_BASE_PROJECTED_RETURN in let guard,en=dest_imp(concl th) in let h,v=strip_comb en in
 let s,post=dest_abs(el 2 v) in
 let result=`edwards_montgomery_u(dalek_field51_number y)(dalek_field51_number z)` in
 let numeric=prove(`!out s. val(read(memory :> bytes256 out)(s:armstate))=read(memory :> bytes(out,32)) s`,
  REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256] THEN CONV_TAC NUM_REDUCE_CONV) in
 let wordout=mk_eq(`read(memory :> bytes256 out) s`,mk_icomb(`word:num->int256`,result)) in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd v;el 1 v;mk_abs(s,mk_conj(post,wordout));el 3 v])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 v) THEN BETA_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC s THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(AP_TERM `word:num->int256` (SPECL[`out:int64`;s] numeric)) THEN ASM_REWRITE_TAC[WORD_VAL];
    ACCEPT_TAC(MP th(ASSUME guard))]));;
