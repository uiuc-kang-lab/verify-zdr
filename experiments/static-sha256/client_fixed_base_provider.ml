(* Project the native scalar's actual instruction images and data words out
   of the contiguous candidate snapshots supplied by the application. *)
let CLIENT_EDWARDS_PROVIDER_IMAGES =
 let s=`s:armstate` in let guard=`client_noise_writer_fixed_images s` in let ctx=ASSUME guard in
 let word n=mk_icomb(`word:num->int64`,mk_small_numeral n) in
 let code p mc=list_mk_comb(`aligned_bytes_loaded`,[s;word p;lhs(concl mc)]) in
 let code_at p mc=
  let len=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc) in
  prove(mk_imp(guard,code p mc),DISCH_TAC THEN REWRITE_TAC[DALEK_CODE_AS_MEMORY;len] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN
    MP_TAC(REWRITE_RULE[client_noise_writer_fixed_images]ctx) THEN MESON_TAC[]) in
 let text=MP(code_at 0x517d04 client_noise_writer_fixed_text)ctx and
     choice=MP(code_at 0x2015b0 client_noise_writer_fixed_choice)ctx and
     tables=MP(code_at 0x305f40 client_noise_writer_fixed_tables)ctx in
 let slice p whole def start len=
   let offset=mk_small_numeral(start-p) and n=mk_small_numeral len in
   let src=lhs(concl def) in let th=MP(SPECL[s;word p;src;offset;n]aligned_bytes_loaded_sub_list)
      (CONJ whole(EQT_ELIM(DIVIDES_CONV(mk_comb(mk_comb(`(divides):num->num->bool`,`4`),offset))))) in
   let comp=RAND_CONV((RAND_CONV(REWR_CONV def)) THENC SUB_LIST_CONV) in
   CONV_RULE(LAND_CONV WORD_NUM_RED_CONV THENC comp)th in
 let codepart (p,mc)=
   let len=length(dest_list(rhs(concl mc))) in
   CONV_RULE(RAND_CONV(REWR_CONV(SYM mc))) (slice 0x517d04 text client_noise_writer_fixed_text p len) in
 let provebytes n base whole def a=
   let th=slice base whole def a n in let addr=word a in
   let value=REWRITE_RULE[DALEK_CODE_AS_MEMORY](ASSUME(concl th)) in
   let raw=CONV_RULE(DEPTH_CONV(LENGTH_CONV ORELSEC WORD_NUM_RED_CONV ORELSEC DIVIDES_CONV))
     (REWRITE_RULE[num_of_bytelist] value) in
   let fact=PROVE_HYP th raw in
   let name,dims=if n=8 then `bytes64:int64->((int64->byte),int64)component`,[BYTES64_WBYTES;DIMINDEX_64]
    else `bytes128:int64->((int64->byte),int128)component`,[BYTES128_WBYTES;DIMINDEX_128] in
   let op=mk_comb((if n=8 then `word:num->int64` else `word:num->int128`),rhs(concl fact)) in
   let target=mk_eq(list_mk_icomb "read"[list_mk_icomb ":>"[`memory`;mk_comb(name,addr)];s],op) in
   prove(mk_imp(guard,target),DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
     REWRITE_TAC(dims@[READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;VAL_WORD]) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
     MP_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]fact) THEN SIMP_TAC[]) in
 let codefacts=map codepart [0x517edc,client_fixed_base_mc;0x519be8,client_edwards_scalar_mul_mc;
   0x519488,client_edwards_table_mc;0x519974,client_edwards_add_mc;0x519130,client_edwards_double_mc;
   0x518ebc,client_edwards_select_mc;0x518ea8,candidate_dalek_black_box_mc;0x5188a0,candidate_dalek_fieldmul_mc;
   0x518154,candidate_dalek_pow2k_mc;0x519368,client_edwards_to_montgomery_mc;
   0x517d04,candidate_dalek_pow22501_mc;0x5182e4,client_edwards_as_bytes_mc] in
 let mem=SPEC s CLIENT_NOISE_FIXED_MEMCPY_LOADED in
 let join=REWRITE_CONV[candidate_memcpy_mc;client_noise_writer_fixed_memcpy_tail;APPEND]
     `APPEND candidate_memcpy_mc client_noise_writer_fixed_memcpy_tail` in
 let mem=REWRITE_RULE[TRANS join(SYM client_edwards_long_memcpy_mc)](MP mem ctx) in
 let numeric=provebytes 16 0x2015b0 choice client_noise_writer_fixed_choice 0x2015b0 ::
  map(provebytes 16 0x305f40 tables client_noise_writer_fixed_tables)([0x305f40;0x305f50]@map(fun i->0x305f90+16*i)(0--9)) @
  map(provebytes 8 0x305f40 tables client_noise_writer_fixed_tables)(map(fun i->0x305f68+8*i)(0--4)) in
 let combined=list_mk_conj([code 0x517edc client_fixed_base_mc;`client_edwards_fixed_scalar_images s`;
     `client_edwards_scalar_double_code s`;`client_edwards_fixed_projection_code s`]@conjuncts(edwards_fixed_base_reads `word 0x305f90:int64`)) in
 GEN_ALL(prove(mk_imp(guard,combined),DISCH_TAC THEN
    REWRITE_TAC[client_edwards_fixed_scalar_images;client_edwards_scalar_double_code;client_edwards_double_leaf_code;client_edwards_fixed_projection_code;
      client_edwards_projection_code;client_edwards_scalar_lookup_image;client_edwards_scalar_add_image;client_edwards_table_mul_data;client_edwards_select_choice_code;
      client_edwards_add_leaf_code;DALEK_FIELD51_AT_COMPONENTS;edwards_niels_twod] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC(mem::(codefacts@map(fun th->MP th ctx)numeric))));;

(* The caller binds the 188-byte short-copy prefix and the contiguous
   208-byte long-copy suffix as two separate read-only intervals. *)
let CLIENT_EDWARDS_PROVIDER_LONG_COPY_SEPARATED = prove
 (`!p:int64 n. nonoverlapping(p,n)(word 0x56c2f0,188) /\
   nonoverlapping(p,n)(word 0x56c3ac,208) ==> nonoverlapping(p,n)(word 0x56c2f0,396)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING;NOT_EXISTS_THM;TAUT `~(a /\ b /\ c) <=> a /\ b ==> ~c`] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `j<188` THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`i:num`;`j-188`]) THEN ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `word_add(word 0x56c3ac)(word(j-188)):int64 = word_add(word 0x56c2f0)(word j)` SUBST1_TAC THENL
    [SUBGOAL_THEN `0x56c3ac+(j-188)=0x56c2f0+j` ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[GSYM WORD_ADD]];
     REWRITE_TAC[]]);;
let CLIENT_EDWARDS_PROVIDER_LAYOUT =
 let b=`base:int64` in let addr n=edwards_select_offset b n in
 let guard=mk_conj(`aligned 16 (base:int64)`,dalek_region_layout `[(base:int64,4992)]` client_noise_writer_fixed_regions) in
 let local=INST[b,`bottom:int64`;addr 4896,`seed:int64`;addr 4928,`out:int64`](SPEC_ALL CLIENT_FIXED_BASE_COMPLETE_SAVED) in
 let area=`(base:int64,4992)` in
 let ro addr len=mk_pair(mk_comb(`word:num->int64`,mk_small_numeral addr),mk_small_numeral len) in
 let small sub=
   let p,n=dest_pair sub in let addr=dest_small_numeral(rand p) in
   let big=if addr>=0x517d04 && addr<0x51a1fc then ro 0x517d04 9464
    else if addr>=0x305f40 && addr<0x306030 then ro 0x305f40 240 else sub in
   let prior=list_mk_icomb "nonoverlapping"[area;big] in let next=list_mk_icomb "nonoverlapping"[area;sub] in
   prove(mk_imp(prior,next),DISCH_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
     MAP_EVERY EXISTS_TAC([fst(dest_pair area);snd(dest_pair area);fst(dest_pair big);snd(dest_pair big)]) THEN
     ASM_REWRITE_TAC[CONTAINED_QFREE;WORD_SUB_REFL;VAL_WORD_0;ADD_CLAUSES;LE_REFL] THEN
       CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV)) in
 let reduced=map small(dest_list client_edwards_fixed_regions) in
 GEN_ALL(prove(mk_imp(guard,fst(dest_imp(concl local))),REWRITE_TAC[ALL;ALLPAIRS;client_edwards_fixed_stack] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping(base:int64,4992)(word 0x56c2f0,396)` ASSUME_TAC THENL
   [MATCH_MP_TAC CLIENT_EDWARDS_PROVIDER_LONG_COPY_SEPARATED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY(fun th->FIRST_ASSUM(fun h->ASSUME_TAC(MP th h)))reduced THEN
  REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ALIGNED_WORD_TAC THEN NO_TAC;NONOVERLAPPING_TAC]));;

(* Specialize the detached wrapper to the exact input, output and stack
   positions at the four handshake calls. *)
let CLIENT_EDWARDS_PROVIDER_RETURN =
 let b=`base:int64` in let at n=edwards_select_offset b n in
 let th=INST[b,`bottom:int64`;at 4896,`seed:int64`;at 4928,`out:int64`;`scalar:int256`,`raw:int256`;
    `returnaddress:int64`,`lr:int64`](SPEC_ALL CLIENT_FIXED_BASE_CALLABLE) in
 let layout=SPEC b CLIENT_EDWARDS_PROVIDER_LAYOUT in let guard=fst(dest_imp(concl layout)) in let ctx=ASSUME guard in
 let run=MP th(CONV_RULE(DEPTH_CONV NUM_RED_CONV)(MP layout ctx)) in
 let f=rand(concl run) in let state=`\s:armstate. read SP s=word_add base (word 4864)` in
 let stable=prove(vsubst[f,`fr:armstate->armstate->bool`;state,`D:armstate->bool`]
    `!s t:armstate. D s /\ fr s t ==> D t`,BETA_TAC THEN REPEAT GEN_TAC THEN
     DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
     MP_TAC(edwards_copy_read_reg f dalek_power_abi `SP`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]) in
 let run=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT(CONJ stable run)) in
 let h,[step;pre;post;frame]=strip_comb(concl run) in
 let point=`word(edwards_montgomery_u (dalek_field51_number(FST(SND(edwards_fixed_result_fields scalar))))
     (dalek_field51_number(FST(SND(SND(edwards_fixed_result_fields scalar)))))):int256` in
 let call=subst[`returnaddress:int64`,`word(0x514258+208):int64`](vsubst[b,`ms:int64`;`client_noise_writer_fixed_images`,`D:armstate->bool`;
     point,`point:int256`]client_noise_public_fixed_base_call) in
 let extra=SPEC `s:armstate` CLIENT_EDWARDS_PROVIDER_IMAGES in
 GEN_ALL(prove(mk_imp(guard,call),DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
   MAP_EVERY EXISTS_TAC[pre;post] THEN BETA_TAC THEN
   CONJ_TAC THENL[X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN STRIP_ASSUME_TAC(MP extra (ASSUME `client_noise_writer_fixed_images s`)) THEN
     ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH];ALL_TAC] THEN
   CONJ_TAC THENL[REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
   MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN CONJ_TAC THENL
    [REWRITE_TAC(dalek_power_abi@[SOME_FLAGS;WORD_ADD_ASSOC_CONSTS;ARITH]) THEN SUBSUMED_MAYCHANGE_TAC;ACCEPT_TAC run]));;
