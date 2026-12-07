let SNOW_OPEN_PACK_KEY_CORE = prove
 (`!outer k nonce s.
     read(memory :> bytes256(word_add outer (word 336)))(s:armstate)=k /\
     read(memory :> bytes32(word_add outer (word 368)))s=word 1 /\
     read(memory :> bytes32(word_add outer (word 372)))s=word 0 /\
     read(memory :> bytes64(word_add outer (word 376)))s=nonce
    ==> read(memory :> bytes128(word_add outer (word 336)))s=word_subword k (0,128) /\
        read(memory :> bytes128(word_add outer (word 352)))s=word_subword k (128,128) /\
        read(memory :> bytes128(word_add outer (word 368)))s=word_join (nonce:int64)(word_join(word 0:int32)(word 1:int32):int64)`,
 REPEAT GEN_TAC THEN DISCH_THEN(fun c->let xs=CONJUNCTS c in
  STRIP_ASSUME_TAC(CONV_RULE(READ_MEMORY_SPLIT_CONV 1 THENC
    REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THENC NUM_REDUCE_CONV THENC
    DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)(hd xs)) THEN MAP_EVERY ASSUME_TAC(tl xs)) THEN
 ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV(READ_MEMORY_MERGE_CONV 1)) THEN
 REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
 ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV(RAND_CONV(READ_MEMORY_MERGE_CONV 1))) THEN
 REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let snow_public_strengthen th extra =
 let g,e=dest_imp(concl th) in let h,a=strip_comb e in let s,p=dest_abs(el 2 a) in
 DISCH g(TAC_PROOF(([],list_mk_comb(h,[hd a;el 1 a;mk_abs(s,mk_conj(p,rand(concl extra)));el 3 a])),
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 a) THEN CONJ_TAC THENL
  [BETA_TAC THEN X_GEN_TAC s THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC extra THEN ASM_REWRITE_TAC[];
   ACCEPT_TAC(MP th(ASSUME g))]));;

let snow_public_images =
 let table=[SNOW_STREAM_BLOCK_IMAGE;SNOW_STREAM_BULK_IMAGE;SNOW_POLY_KEY_IMAGE;
      AEAD_FINAL_CODE_IMAGE `aead_noise_decrypt_mc:byte list` AEAD_NOISE_DECRYPT_EXEC;
      AEAD_FINAL_CODE_IMAGE `aead_stream_apply_mc:byte list` AEAD_STREAM_START_EXEC]
      @ snow_open_cleanup_images @ map(fst o snd)aead_auth_images in
 let pcs=[0xb41eac;0xb44cd4;0xb44358;0xb44118;0xb452e8;0xb446c0;0xb45060;0xb451bc;
          0xb8d3b0;0xb8d220;0xb45184;0xb451c4;0xb46528;0xb43d40] in
 table @ map(fun n->prove(mk_comb(`(divides) 4`,mk_comb(`val:int64->num`,mk_comb(`word:num->int64`,mk_small_numeral n))),
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC DIVIDES_CONV)) pcs;;

let snow_public_slot256 =
 let th=prove(`!p s. read(memory :> bytes(p,32))(s:armstate)=val(read(memory :> bytes256 p)s)`,
  REWRITE_TAC[BYTES256_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_256] THEN CONV_TAC NUM_REDUCE_CONV) in
 prove(`!p s w. read(memory :> bytes256 p)(s:armstate)=w <=> read(memory :> bytes(p,32))s=val w`,REWRITE_TAC[th;VAL_EQ]);;

let snow_public_slot128 =
 let th=prove(`!p s. read(memory :> bytes(p,16))(s:armstate)=val(read(memory :> bytes128 p)s)`,
  REWRITE_TAC[BYTES128_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_128] THEN CONV_TAC NUM_REDUCE_CONV) in
 prove(`!p s w. read(memory :> bytes128 p)(s:armstate)=w <=> read(memory :> bytes(p,16))s=val w`,REWRITE_TAC[th;VAL_EQ]);;

let snow_public_state_normalize th = snow_public_norm(REWRITE_RULE
   (snow_public_slot128::snow_public_slot256::SNOW_OPEN_SLOT64::C_ARGUMENTS::snow_public_images)th);;

let snow_public_link writes first second =
 let rec split t=if is_conj t then split(lhand t)@split(rand t) else [t] in
 let left=snow_public_state_normalize first and right=snow_public_state_normalize second in
 let ended=split(snd(dest_abs(el 2(snd(strip_comb(snd(dest_imp(concl left)))))))) in
 let carry=setify(filter(fun t->not(exists(aconv t)ended))(aead_auth_region_all_fields right)) in
 let range t=match snow_open_byte_field t with Some a->a |None->failwith "not bytes" in
 let regs=mapfilter(fun t->if is_eq t then let r=hd(snd(strip_comb(lhs t))) in
        if is_const r then r else failwith "not a register" else failwith "not read")carry in
 let mem=mapfilter range carry in
 if length regs + length mem <> length carry then
  (List.iter print_term(filter(fun t->not (can range t))carry);failwith "unsupported public input") else
 snow_open_chain(aead_auth_carry writes left carry regs [] mem [] []) right;;

let CANDIDATE_SNOW_OPEN_AFTER_COPY =
 let key=INST[`outer:int64`,`sp:int64`;`key:int256`,`k:int256`;`keyptr:int64`,`key:int64`]
          (SPEC_ALL CANDIDATE_SNOW_OPEN_KEY_AND_CORE) in
 let packed=snow_public_strengthen key (SPECL[`outer:int64`;`key:int256`;`nonce:int64`;`s:armstate`] SNOW_OPEN_PACK_KEY_CORE) in
 let dispatch=INST[`word 1:int32`,`previous:int32`](SPEC_ALL CANDIDATE_SNOW_OPEN_FROM_POLY_INIT) in
 GEN_ALL(snow_public_link `[(outer:int64,512);(word_sub outer (word 96),96);(word_sub outer (word 272),176);
                            (word_sub outer (word 112),16)]` packed dispatch);;
