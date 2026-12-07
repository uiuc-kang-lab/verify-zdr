(* Use the ciphertext read by Poly1305 for the ChaCha input as well. The
   extra word and byte views in the stream precondition follow from this
   one bounded read of the actual destination. *)
let CANDIDATE_SNOW_TRANSPORT_OPEN =
 let th=SPEC_ALL CANDIDATE_SNOW_TRANSPORT_OPEN_LENGTH in
 let msg=`snow_open_block cipher` and plain=`\i. snow_open_byte cipher (64*(len DIV 64)+i)` in
 let run=INST[msg,mk_var("msg",type_of msg);plain,`plain:num->byte`]th in
 let g,e=dest_imp(concl run) in let h,args=strip_comb e in let s,p=dest_abs(el 1 args) in
 let block=find_term (fun t->is_forall t && can(find_term(fun w->is_const w && fst(dest_const w)="snow_open_block"))t) p in
 let tail=find_term (fun t->let f,a=strip_comb t in is_const f && fst(dest_const f)="chacha20_stream_bytes" && length a=4) p in
 let entry=mk_abs(s,rand(concl(REWRITE_CONV[](subst[`T`,block;`T`,tail]p)))) in
 let stage=MP run(ASSUME g) in
 GEN_ALL(DISCH g(TAC_PROOF(([],list_mk_comb(h,[hd args;entry;el 2 args;el 3 args])),
   MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 args) THEN CONJ_TAC THENL
    [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     MP_TAC(SPEC `len:num` CHACHA20_STREAM_DECOMPOSE) THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
      [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SNOW_OPEN_SNAPSHOT_BLOCK THEN EXISTS_TAC `len:num` THEN
       ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
       MATCH_MP_TAC SNOW_OPEN_SNAPSHOT_TAIL THEN ASM_REWRITE_TAC[]];
     ACCEPT_TAC stage])));;

(* Native layout for sizes on both sides of the scalar/bulk branches,
   including the complete service receive limit and full provider limit. *)
let SNOW_TRANSPORT_OPEN_LENGTH_GEOMETRY =
 let g,_=dest_imp(concl(SPEC_ALL CANDIDATE_SNOW_TRANSPORT_OPEN)) in
 let fixed=[`word 0x40000b0:int64`,`outer:int64`;`word 0x5000000:int64`,`dst:int64`;
     `word_add (word 0x6000000) (word len):int64`,`tag:int64`;`word 0x7000000:int64`,`ad:int64`;
     `word 0x8000000:int64`,`result:int64`] in
 let one len alen=vsubst[mk_small_numeral len,`len:num`;mk_small_numeral alen,`alen:num`] (vsubst fixed g) in
 GEN_ALL(prove(list_mk_conj[one 1 0;one 63 33;one 64 0;one 65 16;one 16401 0;one 65519 0],
   REWRITE_TAC[aead_poly_decrypt_tag_layout;chacha20_stream_geometry;chacha20_bulk_address;
       chacha20_counter;chacha20_ietf_state;ALLPAIRS;ALL;APPEND;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]));;
