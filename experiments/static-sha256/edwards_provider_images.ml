(* Project the native scalar's actual instruction images and data words out
   of the contiguous candidate snapshots supplied by the application. *)
let EDWARDS_PROVIDER_IMAGES =
 let s=`s:armstate` in let guard=`noise_writer_fixed_images s` in let ctx=ASSUME guard in
 let word n=mk_icomb(`word:num->int64`,mk_small_numeral n) in
 let code p mc=list_mk_comb(`aligned_bytes_loaded`,[s;word p;lhs(concl mc)]) in
 let code_at p mc=
  let len=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc) in
  prove(mk_imp(guard,code p mc),DISCH_TAC THEN REWRITE_TAC[DALEK_CODE_AS_MEMORY;len] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN
    MP_TAC(REWRITE_RULE[noise_writer_fixed_images]ctx) THEN MESON_TAC[]) in
 let text=MP(code_at 0xb45384 noise_writer_fixed_text)ctx and
     choice=MP(code_at 0x200510 noise_writer_fixed_choice)ctx and
     tables=MP(code_at 0xad4fc0 noise_writer_fixed_tables)ctx in
 let slice p whole def start len=
   let offset=mk_small_numeral(start-p) and n=mk_small_numeral len in
   let src=lhs(concl def) in let th=MP(SPECL[s;word p;src;offset;n]aligned_bytes_loaded_sub_list)
      (CONJ whole(EQT_ELIM(DIVIDES_CONV(mk_comb(mk_comb(`(divides):num->num->bool`,`4`),offset))))) in
   let comp=RAND_CONV((RAND_CONV(REWR_CONV def)) THENC SUB_LIST_CONV) in
   CONV_RULE(LAND_CONV WORD_NUM_RED_CONV THENC comp)th in
 let codepart (p,mc)=
   let len=length(dest_list(rhs(concl mc))) in
   CONV_RULE(RAND_CONV(REWR_CONV(SYM mc))) (slice 0xb45384 text noise_writer_fixed_text p len) in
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
 let codefacts=map codepart [0xb4555c,candidate_fixed_base_mc;0xb47268,candidate_edwards_scalar_mul_mc;
   0xb46b08,candidate_edwards_table_mc;0xb46ff4,candidate_edwards_add_mc;0xb467b0,candidate_edwards_double_mc;
   0xb4653c,candidate_edwards_select_mc;0xb46528,candidate_dalek_black_box_mc;0xb45f20,candidate_dalek_fieldmul_mc;
   0xb457d4,candidate_dalek_pow2k_mc;0xb469e8,candidate_edwards_to_montgomery_mc;
   0xb45384,candidate_dalek_pow22501_mc;0xb45964,candidate_edwards_as_bytes_mc] in
 let mem=SPEC s NOISE_FIXED_MEMCPY_LOADED in
 let join=REWRITE_CONV[candidate_memcpy_mc;noise_writer_fixed_memcpy_tail;APPEND]
     `APPEND candidate_memcpy_mc noise_writer_fixed_memcpy_tail` in
 let mem=REWRITE_RULE[TRANS join(SYM candidate_edwards_long_memcpy_mc)](MP mem ctx) in
 let numeric=provebytes 16 0x200510 choice noise_writer_fixed_choice 0x200510 ::
  map(provebytes 16 0xad4fc0 tables noise_writer_fixed_tables)([0xad4fc0;0xad4fd0]@map(fun i->0xad5010+16*i)(0--9)) @
  map(provebytes 8 0xad4fc0 tables noise_writer_fixed_tables)(map(fun i->0xad4fe8+8*i)(0--4)) in
 let combined=list_mk_conj([code 0xb4555c candidate_fixed_base_mc;`edwards_fixed_scalar_images s`;
     `edwards_scalar_double_code s`;`edwards_fixed_projection_code s`]@conjuncts(edwards_fixed_base_reads `word 0xad5010:int64`)) in
 GEN_ALL(prove(mk_imp(guard,combined),DISCH_TAC THEN
    REWRITE_TAC[edwards_fixed_scalar_images;edwards_scalar_double_code;edwards_double_leaf_code;edwards_fixed_projection_code;
      edwards_projection_code;edwards_scalar_lookup_image;edwards_scalar_add_image;edwards_table_mul_data;edwards_select_choice_code;
      edwards_add_leaf_code;DALEK_FIELD51_AT_COMPONENTS;edwards_niels_twod] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC(mem::(codefacts@map(fun th->MP th ctx)numeric))));;
