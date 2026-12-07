(* All code and data snapshots used by the fixed-base contracts coexist in
   one ARM state. The actual nested writer allocation also clears them. *)
let CANDIDATE_NOISE_WRITER_FIXED_IMAGES_INHABITED =
  let images=[candidate_snow_set_mc;candidate_memcpy_mc;noise_writer_fixed_text;noise_writer_fixed_choice;noise_writer_fixed_tables;noise_writer_fixed_memcpy_tail] in
  let lens=map(fun mc->CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc)) images in
  let cells=map2 (fun region mc->let a,n=dest_pair region in a,n,mk_comb(`num_of_bytelist`,lhs(concl mc)))
    (dest_list noise_writer_fixed_regions) images in
  let put (a,n,v) s=vsubst[a,`a:int64`;n,`k:num`;v,`v:num`;s,`old:armstate`]
    `write(memory :> bytes(a,k)) v old` in
  let away (a,n,_) (b,k,_) = if aconv a b then [] else
    let th=SPECL[a;n;b;k] candidate_example_other in
    [MP th (prove(lhand(concl th),REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV))] in
  let same (a,n,v)=let th=SPEC_ALL (SPECL[a;n;rand v]candidate_example_write_code) in
    GEN_ALL(MP th (prove(lhand(concl th),REWRITE_TAC lens THEN CONV_TAC NUM_REDUCE_CONV))) in
  let code=[AEAD_FINAL_CODE_IMAGE `candidate_snow_set_mc:byte list` CANDIDATE_SNOW_SET_EXEC;
            AEAD_FINAL_CODE_IMAGE `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC] in
  prove(`?s. noise_writer_fixed_images s`,EXISTS_TAC(itlist put cells `@old:armstate. T`) THEN
    REWRITE_TAC(noise_writer_fixed_images::code @ flat(allpairs away cells cells) @ map same cells) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let CANDIDATE_NOISE_WRITER_FIXED_PRIVATE_LAYOUT =
  let guard,_=dest_imp(concl(SPEC_ALL CANDIDATE_NOISE_WRITER_PRIVATE_FIXED_IMAGES)) in
  let at offset=mk_comb(`word:num->int64`,mk_small_numeral(0x60001000+offset)) in
  let pointers=[-5104,`ms:int64`;912,`adapter:int64`;1040,`state:int64`;1232,`peer:int64`;
                1296,`dst:int64`;1424,`obj:int64`;1552,`shaobj:int64`;1936,`private:int64`] in
  let address,other=partition(fun t->subset(frees t)(map snd pointers)) (conjuncts guard) in
  if length other<>2 then failwith "writer fixed-base call obligations" else
  let layout=vsubst(map(fun (x,v)->at x,v) pointers)(list_mk_conj address) in
  prove(layout,REWRITE_TAC[candidate_hash_pair_layout;ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
