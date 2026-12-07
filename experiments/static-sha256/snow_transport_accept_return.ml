(* Convert live word slots to their little-endian byte snapshots so the
   post-stream frame accounts for every saved return address and register. *)
let SNOW_OPEN_SLOT64 = prove
 (`!p s w. read(memory :> bytes64 p)(s:armstate)=w <=>
           read(memory :> bytes(p,8))s=val w`,REWRITE_TAC[SNOW_OPEN_BYTES64;VAL_EQ]);;

let SNOW_OPEN_BYTES256 = prove
 (`!p s. read(memory :> bytes(p,32))(s:armstate)=val(read(memory :> bytes256 p)s)`,
  REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let SNOW_OPEN_RESULT_HALVES = prove
 (`!p s a b. read (memory :> bytes128 p)(s:armstate)=a /\
            read (memory :> bytes128(word_add p (word 16)))s=b
       ==> read (memory :> bytes(p,32))s=val(word_join b a:int256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SNOW_OPEN_BYTES256;VAL_EQ] THEN
  CONV_TAC(LAND_CONV(READ_MEMORY_MERGE_CONV 1)) THEN ASM_REWRITE_TAC[]);;

let snow_open_byte_field t =
 if not(is_eq t) then None else try
 let f,args=strip_comb(lhs t) in if fst(dest_const f)<>"read" then failwith "not read" else
 let b,pn=dest_comb(rand(hd args)) in if fst(dest_const b)<>"bytes" then None
 else Some(dest_pair pn)
 with Failure _ -> None;;

let snow_open_cleanup_images =
 [AEAD_FINAL_CODE_IMAGE `aead_detached_decrypt_mc:byte list` AEAD_DETACHED_DECRYPT_EXEC;
  AEAD_FINAL_CODE_IMAGE `aead_stream_drop_mc:byte list` AEAD_STREAM_DROP_EXEC];;

let snow_transport_call_normalize = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
 REWRITE_RULE[SNOW_OPEN_SLOT64;WORD_ZX_0;WORD_ZX_1;
  WORD_RULE `word_add (word_sub (x:int64)(word 96))(word 96)=x`;
  WORD_RULE `word_add (word_sub (x:int64)(word 176))(word 176)=x`];;

let CANDIDATE_SNOW_TRANSPORT_ACCEPT32_RETURN =
 let detached=`word_sub (outer:int64)(word 176)` and obj=`word_add (outer:int64)(word 132)` in
 let streamsp=mk_binop `word_sub:int64->int64->int64` detached `word 96:int64`
 and core=mk_binop `word_add:int64->int64->int64` obj `word 56:int64` in
 let low=`word_xor (word_join (p1:int64) (p0:int64):int128) (snow_key_raw v)`
 and high=`word_xor (word_join (p3:int64) (p2:int64):int128) (snow_key_pad v)` in
 let plain=vsubst[low,`lo:int128`;high,`hi:int128`] `val(word_join (hi:int128) (lo:int128):int256)` in
 let last=snow_transport_call_normalize(REWRITE_RULE snow_open_cleanup_images
    (INST[`T`,`ok:bool`;`32`,`clen:num`;plain,`before:num`] (SPEC_ALL CANDIDATE_SNOW_TRANSPORT_COMPLETE_RETURN))) in
 let fields=aead_auth_region_all_fields last in
 let output=vsubst[plain,`value:num`] `read(memory :> bytes(dst,32))(s:armstate)=value` in
 let mem=filter(fun t -> snow_open_byte_field t <> None && not(aconv t output)) fields in
 let areas=map (fun t->match snow_open_byte_field t with Some area->area|None->failwith "expected bytes") mem in
 let regs=[`X19`;`X22`] in
 let props=mem@[vsubst[obj,`obj:int64`] `read X19(s:armstate)=obj`;`read X22(s:armstate)=word 0`] in
 let substitutions=[streamsp,`sp:int64`;core,`core:int64`;`word 0xb44a18:int64`,`lr:int64`] in
 let frame=vsubst substitutions `[(sp:int64,96);(word_sub sp (word 176),176);(word_sub sp (word 16),16);
        (word_add (core:int64)(word 48),4);(word_add core (word 64),64);(word_add core (word 128),1);(dst:int64,32)]` in
 let stream=INST substitutions (SPEC_ALL CANDIDATE_SNOW_TRANSPORT_STREAM32) in
 let kept=snow_transport_call_normalize(aead_auth_carry frame stream props regs [] areas [] []) in
 let g,e=dest_imp(concl kept) in let op,args=strip_comb e in let s,q=dest_abs(el 2 args) in
 let stronger=list_mk_comb(op,[hd args;el 1 args;mk_abs(s,mk_conj(q,vsubst[s,`s:armstate`]output));el 3 args]) in
 let stage=DISCH g(TAC_PROOF((["run",MP kept (ASSUME g)],stronger),
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 args) THEN CONJ_TAC THENL
    [BETA_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SNOW_OPEN_RESULT_HALVES THEN ASM_REWRITE_TAC[];
     FIRST_ASSUM ACCEPT_TAC])) in
 let fixed=map(fun n->prove(mk_comb(`(divides) 4`,mk_comb(`val:int64->num`,mk_comb(`word:num->int64`,mk_small_numeral n))),
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC DIVIDES_CONV)) [0xb446c0;0xb43d40] in
 GEN_ALL(aead_auth_region_chain stage (REWRITE_RULE fixed last));;
