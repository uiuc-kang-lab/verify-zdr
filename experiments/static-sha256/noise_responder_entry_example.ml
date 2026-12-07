(* Separate the live object, constructor receiver, input, output and complete
   call stack while allowing both private and binding words to be arbitrary. *)
let noise_responder_allocation =
 let at n=mk_comb(`word:num->int64`,mk_small_numeral n) in
 [at 0x62000000,`ms:int64`;at 0x62010000,`obj:int64`;at 0x62020000,`out:int64`;
  at 0x62030000,`shaobj:int64`;at 0x62040000,`receiver:int64`;at 0x62050000,`private:int64`;
  at 0x62060000,`binding:int64`;at 1,`token:int64`];;

let CANDIDATE_RESPONDER_ORIGINAL_LAYOUT =
 let native=INST noise_responder_allocation (SPEC_ALL CANDIDATE_RESPONDER_ORIGINAL_FROM_FIXED_BASE_RULE) in
 let calls,layout=partition is_forall (conjuncts(fst(dest_imp(concl native)))) in
 if length calls<>1 || frees(list_mk_conj layout)<>[] then failwith "constructor static layout" else
 prove(list_mk_conj layout,
   REWRITE_TAC[candidate_hash_pair_layout;ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let CANDIDATE_RESPONDER_ORIGINAL_ENTRY =
 let native=INST noise_responder_allocation(SPEC_ALL CANDIDATE_RESPONDER_ORIGINAL_FROM_FIXED_BASE_RULE) in
 let _,run=dest_imp(concl native) in
 let state,target=dest_abs(el 1(snd(strip_comb run))) in
 let word256=prove(`!p s. read(memory :> bytes256 p) (s:armstate)=word(read(memory :> bytes(p,32)) s)`,
    REWRITE_TAC[HASH_TRANSCRIPT_READ_WORDS;WORD_VAL]) in
 let lengths=map fst[CANDIDATE_BUILD_RESPONDER_EXEC;CANDIDATE_PUBLIC_ADAPTER_EXEC;CANDIDATE_SNOW_PUBKEY_EXEC;
    CANDIDATE_SNOW_SET_EXEC;CANDIDATE_HASH_EXEC;SHA256_RESET_EXEC;SHA_INPUT_PREFIX_EXEC;SHA_RESULT_EXEC;
    CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;CANDIDATE_COMPRESS_EXEC] in
 let size mc=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc) in
 let defs=[noise_writer_fixed_images;HASH_SHORT_STATIC_CODE;SHA_STREAM_CODE_IMAGE;C_ARGUMENTS;
   word256;candidate_example_reads] @ lengths @ map size
    [noise_writer_fixed_text;noise_writer_fixed_choice;noise_writer_fixed_tables;noise_writer_fixed_memcpy_tail] in
 let calculate=DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV) in
 let norm=REWRITE_CONV defs THENC calculate in
 let facts=conjuncts(rhs(concl(norm target))) in
 let locate tm=
  let r,v=dest_eq tm in
  let q=if is_comb r && is_const(rator r) && fst(dest_const(rator r))="word" then rand r else r in
  let h,arguments=strip_comb q in if not(is_const h && fst(dest_const h)="read" && last arguments=state) then failwith "read" else
  let field=hd arguments in if is_const field then failwith "register" else
  let ptr,len=dest_pair(rand(rand field)) in
  let value=if q=r then v else if is_comb v && is_const(rator v) && fst(dest_const(rator v))="word"
    then rand v else mk_icomb(`val:N word->num`,v) in ptr,len,value in
 let cells=setify(mapfilter locate facts) in
 let register tm=let r,v=dest_eq tm in let h,a=strip_comb r in
  if is_const h && fst(dest_const h)="read" && length a=2 && is_const(hd a) then hd a,v else failwith "register" in
 let regs=setify(mapfilter register facts) in
 let writecell (ptr,len,v) t=vsubst[ptr,`p:int64`;len,`n:num`;v,`x:num`;t,`s:armstate`]
   `write(memory :> bytes(p,n)) x s` in
 let data=itlist writecell cells `@s:armstate.T` in
 let initial=itlist(fun(c,v) s->list_mk_icomb "write"[c;v;s]) regs data in
 let same (p,n,v)=let code=is_comb v && is_const(rator v) && fst(dest_const(rator v))="num_of_bytelist" in
   let rule=SPEC_ALL(if code then SPECL[p;n;rand v]candidate_example_write_code else SPECL[p;n;v]candidate_example_write_num) in
   let bounds=if not code && is_comb v && is_const(rator v) && fst(dest_const(rator v))="val"
     then [CONV_RULE(DEPTH_CONV(DIMINDEX_CONV ORELSEC NUM_RED_CONV))(ISPEC(rand v)VAL_BOUND)] else [] in
   GEN_ALL(MP rule(prove(lhand(concl rule),REWRITE_TAC defs THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC bounds))) in
 let apart (p,n,_) (q,k,_)=if p=q then [] else let t=SPECL[p;n;q;k]candidate_example_other in
   [MP t(prove(lhand(concl t),REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN CONV_TAC calculate))] in
 let writes=map same cells @ flat(allpairs apart cells cells) in
 GEN_ALL(prove(mk_exists(state,target),EXISTS_TAC initial THEN CONV_TAC norm THEN
   REPEAT(CHANGED_TAC(REWRITE_TAC(writes@[WORD_VAL]) THEN CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV))) THEN
   CONV_TAC calculate THEN REWRITE_TAC(writes@[WORD_VAL])));;

let CANDIDATE_RESPONDER_ORIGINAL_EXECUTION =
 let native=INST noise_responder_allocation(SPEC_ALL CANDIDATE_RESPONDER_ORIGINAL_FROM_FIXED_BASE_RULE) in
 let guard,_=dest_imp(concl native) in let leaf=find is_forall(conjuncts guard) in
 let facts=ASSUME leaf::CONJUNCTS CANDIDATE_RESPONDER_ORIGINAL_LAYOUT in
 let rec collect t=if is_conj t then let a,b=dest_conj t in CONJ(collect a)(collect b)
   else let h=find(fun th->aconv(concl th)t)facts in EQ_MP(ALPHA(concl h)t)h in
 let run=REWRITE_RULE[ensures](MP native(collect guard)) in
 let s,rule=dest_forall(concl run) in let pre,post=dest_imp rule in
 let initial=SPEC_ALL CANDIDATE_RESPONDER_ORIGINAL_ENTRY in
 let v,predicate=dest_exists(concl initial) in let pick=mk_select(v,predicate) in
 let before=SELECT_RULE initial in let result=MP(SPEC pick run) before in
 GEN_ALL(DISCH leaf(EXISTS(mk_exists(s,mk_conj(pre,post)),pick)(CONJ before result)));;
