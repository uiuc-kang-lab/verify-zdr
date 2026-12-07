(* RFC 4231 case 1 uses a twenty-byte key. The reference vector supplies the
   equivalent zero-extended 32-byte Noise key and the eight bytes "Hi There". *)
let candidate_rfc4231_subst =
  let head,msg = dest_comb(lhs(concl NOISE_HMAC_SHA256_RFC4231_1)) in
  [rand head,`k:int256`;msg,`msg:byte list`;`word 8:int64`,`len:int64`] @
  filter (fun (_,v) -> v <> `len:int64`) candidate_example_subst;;

let CANDIDATE_HMAC_RFC4231_GEOMETRY = prove
 (vsubst candidate_rfc4231_subst
    (mk_conj(candidate_hmac_value_geometry,`val(len:int64) = LENGTH(msg:byte list)`)),
  REWRITE_TAC[ALL;ALLPAIRS;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64;LENGTH_MAP;LENGTH] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let CANDIDATE_HMAC_RFC4231_ENTRY_INHABITED =
  let entry = vsubst candidate_rfc4231_subst
    `aligned_bytes_loaded s (word 0xb0740c) candidate_hmac_mc /\ read PC s = word 0xb0740c /\
     aligned_bytes_loaded s (word 0xb4153c) clear_bytes_mc /\ candidate_hmac_value_domain receiver obj s /\
     read SP s = word_add ms (word 720) /\ C_ARGUMENTS [result;receiver;key;data;len] s /\
     read X29 s = fp /\ read X30 s = lr /\ read X19 s = x19 /\ read X20 s = x20 /\
     read (memory :> bytes(key,32)) s = val(k:int256) /\
     read (memory :> bytes(data,val(len:int64))) s = num_of_bytelist msg /\
     read (memory :> bytes128(word_add ms (word 528))) s = word 1 /\
     read (memory :> bytes128(word_add ms (word 592))) s = word 2 /\
     read (memory :> bytes128(word_add ms (word 656))) s = word 3` in
  let lengths = map (fun mc -> CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` mc))
    [candidate_hmac_mc;clear_bytes_mc;candidate_hash_mc;sha256_reset_mc;sha_input_mc;sha_result_mc;
     candidate_memcpy_mc;candidate_memset_mc;candidate_compress_mc] in
  let norm = REWRITE_CONV[candidate_hmac_value_domain;candidate_hmac_domain;candidate_hmac_value_members;MEM;
                          C_ARGUMENTS;MAP;num_of_bytelist] THENC
             DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV in
  let numeric = `bytes:int64#num->((int64->byte),num)component` in
  let cell entry =
    if not (is_eq entry) then
      let _,args = strip_comb entry in
      let a,mc = el 1 args,el 2 args in
      let k = rhs(concl(REWRITE_CONV lengths (mk_icomb(`LENGTH:byte list->num`,mc)))) in
      Some(a,k,mk_icomb(`num_of_bytelist`,mc))
    else let rd,v = dest_eq entry in let c = rand(rator rd) in
      if not(is_comb c) then None else let field = rand c in
      if rator field = numeric then let a,k = dest_pair(rand field) in Some(a,k,v)
      else let k = if rator field = `bytes64:int64->((int64->byte),int64)component` then `8` else `16` in
        Some(rand field,k,rand v) in
  let fields = conjuncts(rhs(concl(norm entry))) in
  let cells = mapfilter (fun t -> match cell t with Some c -> c | None -> failwith "register") fields in
  let regs = mapfilter (fun t -> match cell t with None -> let rd,v = dest_eq t in (rand(rator rd),v)
                                           | Some _ -> failwith "memory") fields in
  let put (a,k,v) old = vsubst [a,`a:int64`;k,`k:num`;v,`v:num`;old,`old:armstate`]
    `write (memory :> bytes(a,k)) v old` in
  let witness = itlist (fun (c,v) old -> list_mk_icomb "write" [c;v;old]) regs
                       (itlist put cells `@old:armstate. T`) in
  let distinct (a,k,_) (b,n,_) = if aconv a b then [] else
    let rule = SPECL[a;k;b;n] candidate_example_other in
    [MP rule (prove(lhand(concl rule),REWRITE_TAC[NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
     CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV))] in
  let installed (a,k,v) =
    let rule,reduce = if is_comb v && rator v = `num_of_bytelist` then
      SPECL[a;k;rand v] candidate_example_write_code, REWRITE_CONV lengths THENC NUM_REDUCE_CONV
    else SPECL[a;k;v] candidate_example_write_num, NUM_REDUCE_CONV in
    let rule = SPEC_ALL rule in GEN_ALL(MP rule (EQT_ELIM(reduce(lhand(concl rule))))) in
  let reads = map installed cells @ flat(allpairs distinct cells cells) in
  prove(mk_exists(`s:armstate`,entry),EXISTS_TAC witness THEN CONV_TAC norm THEN
    REWRITE_TAC[aligned_bytes_loaded_word;bytes_loaded;READ_BYTELIST_EQ_BYTES;candidate_example_reads] THEN
    REWRITE_TAC lengths THEN REPEAT(CHANGED_TAC (REWRITE_TAC reads THEN
      CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV))) THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

(* Apply the digest theorem to the installed code, tables and initialized
   register file. The final little-endian memory number contains the 32
   published digest octets in wire order at increasing addresses. *)
let CANDIDATE_HMAC_RFC4231_EXECUTION =
  let native = INST candidate_rfc4231_subst (SPEC_ALL CANDIDATE_HMAC_SHA256_VALUE) in
  let run = REWRITE_RULE[ensures;NOISE_HMAC_SHA256_RFC4231_1]
            (MP native CANDIDATE_HMAC_RFC4231_GEOMETRY) in
  let s,guard = dest_forall(concl run) in
  let old,entry = dest_exists(concl CANDIDATE_HMAC_RFC4231_ENTRY_INHABITED) in
  prove(mk_exists(s,mk_conj(vsubst[s,old]entry,snd(dest_imp guard))),
    MP_TAC CANDIDATE_HMAC_RFC4231_ENTRY_INHABITED THEN
    DISCH_THEN(X_CHOOSE_THEN s STRIP_ASSUME_TAC) THEN EXISTS_TAC s THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[];MATCH_MP_TAC (SPEC s run) THEN ASM_REWRITE_TAC[]]);;
