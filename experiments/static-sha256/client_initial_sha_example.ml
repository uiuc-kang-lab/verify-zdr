(* The selected little-endian code and constants occupy their actual ELF
   addresses. The mutable object, connection and stack do not overlap them. *)
let client_initial_example_subst =
 [`word 0x62000000:int64`,`ms:int64`;`word 0x62010000:int64`,`obj:int64`;
  `word 0x62020000:int64`,`state:int64`;`word 0x62030000:int64`,`dst:int64`;`word 1:byte`,`status:byte`];;

let CLIENT_INITIAL_EXAMPLE_LAYOUT =
 let target=fst(dest_imp(concl(INST client_initial_example_subst (SPEC_ALL CANDIDATE_CLIENT_INITIAL_TRANSCRIPT)))) in
 if frees target<>[] then failwith "unbound client layout" else
 prove(target,REWRITE_TAC[client_initial_state_layout;ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
   CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN REWRITE_TAC[]);;

let CANDIDATE_CLIENT_INITIAL_ENTRY =
 let native=INST client_initial_example_subst(SPEC_ALL CANDIDATE_CLIENT_INITIAL_TRANSCRIPT) in
 let machine=MP native CLIENT_INITIAL_EXAMPLE_LAYOUT in
 let state,target=dest_abs(el 1(snd(strip_comb(concl machine)))) in
 let word256=prove(`!p s. read(memory :> bytes256 p) (s:armstate)=word(read(memory :> bytes(p,32)) s)`,
    REWRITE_TAC[HASH_TRANSCRIPT_READ_WORDS;WORD_VAL]) in
 let byte=prove(`!p s. read(memory :> bytes8 p) (s:armstate)=word(read(memory :> bytes(p,1)) s)`,
    REWRITE_TAC[bytes8;READ_COMPONENT_COMPOSE;asword;through;read]) in
 let defs=[client_initial_sha_domain;SHA_STREAM_CODE_IMAGE;word256;byte;candidate_example_reads] @
   map fst [CANDIDATE_CLIENT_INITIATE_EXEC;CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;
     CLIENT_SHA_RESULT_EXEC;CANDIDATE_COMPRESS_EXEC;CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC] in
 let calculate=DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV) in
 let norm=REWRITE_CONV defs THENC calculate in
 let facts=conjuncts(rhs(concl(norm target))) in
 let memory tm=
  let r,v=dest_eq tm in
  let q=if is_comb r && is_const(rator r) && fst(dest_const(rator r))="word" then rand r else r in
  let h,args=strip_comb q in if not(is_const h && fst(dest_const h)="read" && last args=state) then failwith "read" else
  let field=hd args in let ptr,len=dest_pair(rand(rand field)) in
  let value=if q=r then v else if is_comb v && is_const(rator v) && fst(dest_const(rator v))="word"
    then rand v else mk_icomb(`val:N word->num`,v) in ptr,len,value in
 let cells=setify(mapfilter memory facts) in
 let register tm=let r,v=dest_eq tm in let h,a=strip_comb r in
  if is_const h && fst(dest_const h)="read" && length a=2 && is_const(hd a) then hd a,v else failwith "register" in
 let regs=setify(mapfilter register facts) in
 let writecell (ptr,len,v) t=vsubst[ptr,`p:int64`;len,`n:num`;v,`x:num`;t,`s:armstate`]
   `write(memory :> bytes(p,n)) x s` in
 let initial=itlist(fun(c,v) s->list_mk_icomb "write"[c;v;s]) regs (itlist writecell cells `@s:armstate.T`) in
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

let CANDIDATE_CLIENT_INITIAL_EXECUTION =
 let native=INST client_initial_example_subst(SPEC_ALL CANDIDATE_CLIENT_INITIAL_TRANSCRIPT) in
 let run=REWRITE_RULE[ensures](MP native CLIENT_INITIAL_EXAMPLE_LAYOUT) in
 let s,rule=dest_forall(concl run) in let pre,post=dest_imp rule in
 let initial=SPEC_ALL CANDIDATE_CLIENT_INITIAL_ENTRY in
 let v,predicate=dest_exists(concl initial) in let pick=mk_select(v,predicate) in
 let before=SELECT_RULE initial in let result=MP(SPEC pick run) before in
 GEN_ALL(EXISTS(mk_exists(s,mk_conj(pre,post)),pick)(CONJ before result));;
