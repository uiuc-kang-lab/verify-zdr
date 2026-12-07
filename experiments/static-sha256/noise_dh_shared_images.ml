(* Fixed- and variable-base execution both use portions of the same linked
   code range. Check their overlapping instruction bytes once in the kernel. *)
let NOISE_DH_FIXED_TEXT_SUBROUTINES =
  let base=0xb45384 in let word n=mk_comb(`word:num->int64`,mk_small_numeral n) in
  let text=lhs(concl noise_writer_fixed_text) in let s=`s:armstate` in
  let instructions=[0xb45518,candidate_dalek_clamp_mc;0xb461b8,candidate_dalek_mul_mc;
     0xb46484,candidate_dalek_nth_mc;0xb46528,candidate_dalek_black_box_mc;
     0xb45adc,candidate_dalek_differential_mc;0xb457d4,candidate_dalek_pow2k_mc;
     0xb45f20,candidate_dalek_fieldmul_mc;0xb45384,candidate_dalek_pow22501_mc;
     0xb455f0,candidate_dalek_affine_mc;0xb45e9c,candidate_mont_zeroize_mc] in
  let length mc=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc) in
  let domain=`noise_writer_fixed_images s` in
  let loaded=prove(mk_imp(domain,list_mk_comb(`aligned_bytes_loaded`,[s;word base;text])),
    REWRITE_TAC[noise_writer_fixed_images;DALEK_CODE_AS_MEMORY;length noise_writer_fixed_text] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN MESON_TAC[]) in
  let portion (address,mc)=
    let offset=mk_small_numeral(address-base) and size=rhs(concl(length mc)) in
    let part=SPECL[s;word base;text;offset;size] aligned_bytes_loaded_sub_list in
    let eq=CONV_RULE(RAND_CONV(REWRITE_CONV[noise_writer_fixed_text] THENC SUB_LIST_CONV))
      (REFL(list_mk_comb(`SUB_LIST:num#num->byte list->byte list`,[mk_pair(offset,size);text]))) in
    let image=TRANS eq (SYM mc) in
    let step=MP part (CONJ (MP loaded (ASSUME domain))
      (EQT_ELIM(DIVIDES_CONV(mk_icomb(mk_icomb(`(divides):num->num->bool`,`4`),offset))))) in
    CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)(REWRITE_RULE[image;GSYM WORD_ADD] step) in
  GEN s(DISCH domain(end_itlist CONJ (map portion instructions)));;

let CANDIDATE_NOISE_DH_IMAGES_INHABITED =
  let initial=SELECT_RULE CANDIDATE_NOISE_WRITER_FIXED_IMAGES_INHABITED in
  let image=rand(concl initial) and word n=mk_comb(`word:num->int64`,mk_small_numeral n) in
  let dhmc=lhs(concl candidate_snow_dh_mc) in
  let extra=(word 0xb41b34,`156`,mk_comb(`num_of_bytelist`,dhmc))::
    [(word 0xad4f70,`16`,`1`);(word 0xad4f80,`16`,`0`);(word 0x200380,`16`,`256*2 EXP 64`)] @
    map(fun i->word(0xad4f98+8*i),`8`,mk_small_numeral(if i=0 then 121666 else 0))(0--4) in
  let put (a,n,v) s=vsubst[a,`a:int64`;n,`k:num`;v,`v:num`;s,`old:armstate`]
    `write(memory :> bytes(a,k)) v old` in
  let state=itlist put extra image in
  let fixed=map(fun r->let a,n=dest_pair r in a,n,`0`)(dest_list noise_writer_fixed_regions) in
  let apart (a,n,_) (b,k,_)=if aconv a b then [] else
    let th=SPECL[a;n;b;k] candidate_example_other in
    [MP th (prove(lhand(concl th),REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV))] in
  let size=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_snow_dh_mc) in
  let same (a,n,v)=let code=(is_comb v && rator v=`num_of_bytelist`) in
    let th=SPEC_ALL(if code then SPECL[a;n;rand v]candidate_example_write_code else SPECL[a;n;v]candidate_example_write_num) in
    GEN_ALL(MP th (prove(lhand(concl th),REWRITE_TAC[size] THEN CONV_TAC NUM_REDUCE_CONV))) in
  let rules=flat(allpairs apart (fixed @ extra) extra) @ map same extra in
  let static=map noise_snow_image_read [candidate_snow_set_mc;candidate_memcpy_mc] in
  let goal=mk_comb(`noise_writer_fixed_images`,state) in
  let keep=prove(goal,MP_TAC initial THEN REWRITE_TAC(noise_writer_fixed_images::static @ rules)) in
  let embedded=CONJUNCTS(MATCH_MP NOISE_DH_FIXED_TEXT_SUBROUTINES keep) in
  prove(`?s. noise_writer_fixed_images s /\ noise_snow_dalek_domain s`,
    EXISTS_TAC state THEN CONJ_TAC THENL [ACCEPT_TAC keep;ALL_TAC] THEN
    REWRITE_TAC(noise_snow_dalek_domain::dalek_differential_code::dalek_inversion_code::DALEK_FIELD51_AT_COMPONENTS::
      candidate_example_reads::noise_snow_image_read candidate_snow_dh_mc::embedded @ rules) THEN
    CONV_TAC(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN
    REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV));;
