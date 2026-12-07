let EDWARDS_COPIED_TABLE = prove
 (`!dst f s. edwards_copy_words dst 160 f s ==>
   edwards_select_table dst (\i j. f(20*i+j)) s`,
 REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[edwards_select_table;edwards_select_table_row] THEN
 X_GEN_TAC `k:num` THEN DISCH_TAC THEN
 let f=`f:num->int64` and base=`20*k` in
 let cells=REWRITE_RULE[edwards_copy_words](ASSUME `edwards_copy_words dst 160 f s`) in
 MAP_EVERY(fun j->let n=edwards_copy_index base j in let g=mk_binary "<"(n,`160`) in
  let v=MP(SPEC n cells)(MP(prove(mk_imp(`k<8`,g),ARITH_TAC))(ASSUME`k<8`)) in
  ASSUME_TAC(CONV_RULE edwards_copy_norm v))(0--19) THEN
 REWRITE_TAC[el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS;ADD_CLAUSES] THEN
 CONV_TAC edwards_copy_norm THEN ASM_REWRITE_TAC[]);;
let CANDIDATE_EDWARDS_COPY1280_ROWS =
 let th=SPEC_ALL CANDIDATE_EDWARDS_COPY1280_NATIVE in let guard,g=dest_imp(concl th) in
 let h,parts=strip_comb g in let s,post=dest_abs(el 2 parts) in
 let copied=vsubst [s,`s:armstate`] `edwards_select_table dst (\i j. f(20*i+j)) s` in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd parts;el 1 parts;mk_abs(s,mk_conj(post,copied));el 3 parts])),
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 parts) THEN CONJ_TAC THENL
   [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EDWARDS_COPIED_TABLE THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC(MP th(ASSUME guard))]));;
