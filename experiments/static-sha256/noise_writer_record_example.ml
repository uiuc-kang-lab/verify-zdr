(* One initialized machine contains the SHA, HMAC and Snow images and all
   of the selected adapter methods at the original writer allocation. *)
let CANDIDATE_NOISE_WRITER_RECORD_DOMAIN_INHABITED =
  let entry=`noise_writer_record_domain (word 0x60001390) (word 0x60001610) (word 0x60001870) s` in
  let normalize=REWRITE_CONV noise_writer_record_domain_rewrites THENC
    DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV in
  let cell fact =
    let rd,v=dest_eq fact in let r,args=strip_comb rd in
    if (not(is_const r) || fst(dest_const r)<>"read") then failwith "non-memory record condition" else
    let h,fields=strip_comb(rand(hd args)) in
    match fst(dest_const h),fields with
    | "bytes",[pair]->let a,n=dest_pair pair in a,n,v
    | "bytes64",[a]->a,`8`,rand v
    | "bytes128",[a]->a,`16`,rand v
    | _->failwith "unexpected initialized record cell" in
  let cells=mapfilter cell(conjuncts(rhs(concl(normalize entry)))) in
  let put (a,k,v) old=vsubst[a,`a:int64`;k,`k:num`;v,`v:num`;old,`old:armstate`]
    `write(memory :> bytes(a,k)) v old` in
  let away (a,k,_) (b,n,_) = if aconv a b then [] else
    let th=SPECL[a;k;b;n] candidate_example_other in
    [MP th (prove(lhand(concl th),REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
               CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV))] in
  let installed (a,n,v)=let th=if is_comb v && rator v=`num_of_bytelist`
       then SPECL[a;n;rand v] candidate_example_write_code else SPECL[a;n;v] candidate_example_write_num in
    let th=SPEC_ALL th in GEN_ALL(MP th(EQT_ELIM((REWRITE_CONV noise_writer_record_domain_rewrites THENC NUM_REDUCE_CONV)(lhand(concl th))))) in
  let reads=map installed cells @ flat(allpairs away cells cells) in
  prove(mk_exists(`s:armstate`,entry),EXISTS_TAC(itlist put cells `@s:armstate.T`) THEN CONV_TAC normalize THEN
    REWRITE_TAC[candidate_example_reads] THEN REWRITE_TAC reads THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
