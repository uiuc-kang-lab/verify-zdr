(* Start from the simultaneous code/data image witness. Installing the
   arbitrary scalar in its caller slot preserves every bound image range. *)
let CANDIDATE_EDWARDS_PROVIDER_ENTRY_EXISTS =
  let th = SPEC_ALL CANDIDATE_NOISE_WRITER_FIXED_BASE_RULE in
  let guard,execution = dest_imp(concl th) in
  let _,[_;pre;_;_] = strip_comb execution in
  let s,body = dest_abs pre in
  let seed = `word_add base (word 4896):int64` in
  let image = `image:armstate` in
  let resident = ASSUME `noise_writer_fixed_images image` in
  let layout = ASSUME guard in
  let initialized = vsubst [image,`old:armstate`]
    `write(memory :> bytes(word_add base(word 4896),32)) (val(scalar:int256)) old` in
  let registers = [`PC`,`word 0xb4555c:int64`; `SP`,`word_add base (word 4864):int64`;
                   `X0`,seed; `X8`,`word_add base (word 4928):int64`;
                   `X30`,`returnaddress:int64`] in
  let write_register (reg,value) old = list_mk_icomb "write" [reg;value;old] in
  let state = itlist write_register registers initialized in
  let separated = CONJUNCTS(REWRITE_RULE[ALL;ALLPAIRS] layout) in
  let keep region =
    let p,n = dest_pair region in
    let rule = SPECL[p;n;seed;`32`] candidate_example_other in
    let disjoint = prove(mk_imp(guard,fst(dest_imp(concl rule))),
      DISCH_TAC THEN MAP_EVERY ASSUME_TAC separated THEN NONOVERLAPPING_TAC) in
    MATCH_MP rule (MP disjoint layout) in
  let length_of mc = CONV_RULE(RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:byte list->num` mc) in
  let image_as_memory = noise_writer_fixed_images :: DALEK_CODE_AS_MEMORY ::
    map length_of [candidate_snow_set_mc;candidate_memcpy_mc] in
  let unchanged = map keep (dest_list noise_writer_fixed_regions) in
  let value = MP (SPECL[seed;`32`;`val(scalar:int256)`;image] candidate_example_write_num)
    (prove(`32<=2 EXP 64 /\ val(scalar:int256)<2 EXP (8*32)`,
      REWRITE_TAC[ARITH_RULE `8*32=256`;VAL_BOUND_256] THEN CONV_TAC NUM_REDUCE_CONV)) in
  let read_scalar = list_mk_icomb "read"
    [`memory :> bytes256(word_add base (word 4896))`;initialized] in
  let cell = prove(mk_eq(read_scalar,`scalar:int256`),
    ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256;
                ARITH_RULE `256 DIV 8=32`] THEN ACCEPT_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE] value)) in
  let constructed = prove(mk_imp(mk_conj(guard,concl resident),mk_exists(s,body)),
    STRIP_TAC THEN EXISTS_TAC state THEN REWRITE_TAC image_as_memory THEN
    CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV) THEN
    CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REWRITE_TAC[cell] THEN
    REWRITE_TAC(unchanged @ CONJUNCTS(REWRITE_RULE image_as_memory resident))) in
  let witness = CHOOSE(image,CANDIDATE_NOISE_WRITER_FIXED_IMAGES_INHABITED)
    (MP constructed(CONJ layout resident)) in
  GEN_ALL(DISCH guard witness);;
