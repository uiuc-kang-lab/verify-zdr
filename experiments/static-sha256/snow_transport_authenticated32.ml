(* One execution from the detached authenticator, including its actual
   compare, through ChaCha payload block one and both nested returns. *)
let SNOW_OPEN_SLOT8 =
 let bytes=prove(`!p s. read(memory :> bytes(p,1))(s:armstate) =
                    val(read(memory :> bytes8 p)s)`,
    REWRITE_TAC[READ_COMPONENT_COMPOSE;BYTES8_WBYTES;VAL_READ_WBYTES;DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV) in
 prove(`!p s w. read(memory :> bytes8 p)(s:armstate)=w <=>
           read(memory :> bytes(p,1))s=val w`,REWRITE_TAC[bytes;VAL_EQ]);;

let SNOW_OPEN_SLOT32 =
 let bytes=prove(`!p s. read(memory :> bytes(p,4))(s:armstate) =
                    val(read(memory :> bytes32 p)s)`,
    REWRITE_TAC[READ_COMPONENT_COMPOSE;BYTES32_WBYTES;VAL_READ_WBYTES;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV) in
 prove(`!p s w. read(memory :> bytes32 p)(s:armstate)=w <=>
           read(memory :> bytes(p,4))s=val w`,REWRITE_TAC[bytes;VAL_EQ]);;

let CANDIDATE_SNOW_TRANSPORT_AUTHENTICATED32 =
 let sp=`word_sub (outer:int64)(word 176)` and obj=`word_add (outer:int64)(word 132)` in
 let cipher=`val(word_join (word_join (p3:int64) (p2:int64):int128)
                           (word_join (p1:int64) (p0:int64):int128):int256)` in
 let initial=`snow_chacha_initial (key:int256) (nonce:int64)` in
 let v=`chacha20_ietf_state (\i. word_subword (key:int256) (32*i,32)) (word 1)
                 (\i. if i=0 then word 0 else word_subword (nonce:int64) (32*(i-1),32))` in
 let authsub=[`0xb446c0`,`pc:num`;sp,`sp:int64`;obj,`obj:int64`;`dst:int64`,`ct:int64`;
              `32`,`clen:num`;`word 0xb421c0:int64`,`lr:int64`;`result:int64`,`saved19:int64`;
              `word 32:int64`,`saved20:int64`;cipher,`cipher:num`;
              mk_comb(`snow_key_raw`,initial),`raw:int128`;
              mk_comb(`snow_poly_pad_words`,mk_comb(`snow_key_pad`,initial)),mk_var("pad",snd(dest_fun_ty(type_of `snow_poly_pad_words`)))] in
 let auth=INST authsub (SPEC_ALL CANDIDATE_SNOW_TRANSPORT_AUTHENTICATE) in
 let g,e=dest_imp(concl auth) in let _,args=strip_comb e in
 let dec,_=dest_cond(find_term is_cond(el 2 args)) in let guard=mk_conj(g,dec) in
 let geometry,yes=CONJ_PAIR(ASSUME guard) in
 let absnorm=snow_transport_call_normalize o REWRITE_RULE[C_ARGUMENTS] in
 let left=absnorm(DISCH guard(REWRITE_RULE[yes](MP auth geometry))) in
 let streamimg=AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC in
 let fixed=map(fun n->prove(mk_comb(`(divides) 4`,mk_comb(`val:int64->num`,mk_comb(`word:num->int64`,mk_small_numeral n))),
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC DIVIDES_CONV)) [0xb44cd4;0xb44358;0xb44118] in
 let counter=REWRITE_CONV[chacha20_ietf_state;FST;SND] (mk_comb(`FST:(int32#int32#int32#int32)->int32`, funpow 3 (fun t->mk_icomb(`SND`,t)) v)) in
 let right=absnorm(REWRITE_RULE
     (fixed@[counter;streamimg;SNOW_STREAM_BLOCK_IMAGE;SNOW_STREAM_BULK_IMAGE;CHACHA20_MEMORY_WORD_FIELDS;
             SNOW_OPEN_SLOT8;SNOW_OPEN_SLOT32])
     (INST[v,mk_var("v",type_of v)] (SPEC_ALL CANDIDATE_SNOW_TRANSPORT_ACCEPT32_RETURN))) in
 let rec flatten t=if is_conj t then flatten(lhand t) @ flatten(rand t) else [t] in
 let _,la=strip_comb(snd(dest_imp(concl left))) in let ended=flatten(snd(dest_abs(el 2 la))) in
 let fields=filter(fun t->snow_open_byte_field t<>None && not(exists(aconv t)ended)) (aead_auth_region_all_fields right) in
 let areas=map(fun t->match snow_open_byte_field t with Some area->area|None->failwith "not a byte snapshot") fields in
 let frame=vsubst authsub `[(sp:int64,176);(word_sub sp (word 80),80);(sp,80);(sp,16);
    (word_add (obj:int64)(word 36),20);(word_add(word_sub sp (word 16))(word 12),1)]` in
 GEN_ALL(aead_auth_region_chain (aead_auth_carry frame left fields [] [] areas [] []) right);;

(* Supply the tag word in the machine input itself. A matching input
   needs only layout assumptions outside the machine judgment. *)
let CANDIDATE_SNOW_TRANSPORT_OPEN32 =
 let th=SPEC_ALL CANDIDATE_SNOW_TRANSPORT_AUTHENTICATED32 in
 let g,_=dest_imp(concl th) in
 let decision=find_term (fun t->is_eq t && aconv(lhs t) `val(expected:int128)`) g in
 let value=rhs decision in let word=mk_comb(`word:num->int128`,value) in
 let correct=prove(vsubst[word,`expected:int128`]decision,REWRITE_TAC[VAL_WORD;DIMINDEX_128;MOD_MOD_REFL]) in
 GEN_ALL(REWRITE_RULE[correct](INST[word,`expected:int128`]th));;

let SNOW_TRANSPORT_OPEN32_GEOMETRY =
 let g,_=dest_imp(concl(SPEC_ALL CANDIDATE_SNOW_TRANSPORT_OPEN32)) in
 let sub=[`word 0x40000b0:int64`,`outer:int64`;`word 0x5000000:int64`,`dst:int64`;
     `word 0x6000020:int64`,`tag:int64`;`word 0x7000000:int64`,`ad:int64`;
     `word 0x8000000:int64`,`result:int64`] in
 let one n=vsubst[(mk_small_numeral n),`alen:num`] (vsubst sub g) in
 prove(mk_conj(one 0,one 33),
   REWRITE_TAC[aead_poly_decrypt_tag_layout;ALLPAIRS;ALL;APPEND;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
