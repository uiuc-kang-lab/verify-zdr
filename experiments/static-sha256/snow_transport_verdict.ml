(* Combine the matching and mismatching numerical tag paths at their actual
   shared detached ABI. The wire supplies an arbitrary 128-bit tag. *)
let CANDIDATE_SNOW_TRANSPORT_OPEN_VERDICT =
 let yes=SPEC_ALL CANDIDATE_SNOW_TRANSPORT_OPEN_BYTES in
 let gy,ey=dest_imp(concl yes) in let h,y=strip_comb ey in let st,yp=dest_abs(el 1 y) in
 let tag_at=`read (memory :> bytes128 tag)(s:armstate)` in
 let tag=rhs(find_term(fun t->is_eq t && aconv(lhs t)(vsubst[st,`s:armstate`]tag_at))yp) in
 let expected=`expected:int128` in let match_tag=mk_eq(expected,tag) in
 let zero=`snow_chacha_initial (key:int256) (nonce:int64)` in
 let pad=mk_comb(`snow_poly_pad_words`,mk_comb(`snow_key_pad`,zero)) in
 let no=snow_transport_call_normalize(REWRITE_RULE[C_ARGUMENTS]
        (INST[`len:num`,`clen:num`;mk_comb(`snow_key_raw`,zero),`raw:int128`;
              pad,mk_var("pad",type_of pad)](SPEC_ALL CANDIDATE_SNOW_TRANSPORT_REJECT_PUBLIC_RETURN))) in
 let gn,en=dest_imp(concl no) in let _,n=strip_comb en in
 let numeric=find_term(fun t->is_eq t && aconv(lhs t)`val(expected:int128)`) gn in
 let eqtest=prove(mk_eq(numeric,match_tag),GEN_REWRITE_TAC (RAND_CONV) [GSYM VAL_EQ] THEN
     REWRITE_TAC[VAL_WORD;DIMINDEX_128;MOD_MOD_REFL]) in
 let no=REWRITE_RULE[eqtest] no in let gn,_=dest_imp(concl no) in
 let no_guard=rand(concl(REWRITE_CONV[](subst[`T`,mk_neg match_tag]gn))) in
 let rec flatten t=if is_conj t then flatten(lhand t) @ flatten(rand t) else [t] in
 let yfields=flatten(subst[expected,tag]yp) in
 let nfields=flatten(snd(dest_abs(el 1 n))) in
 let common=mk_abs(st,list_mk_conj(yfields @ filter(fun t->not(exists(aconv t)yfields))nfields)) in
 let guard=mk_conj(gy,no_guard) in
 if vfree_in expected guard then failwith "received tag must be unrestricted by geometry" else
 let a,b=CONJ_PAIR(ASSUME guard) in
 let accepted=MP yes a and rejected=MP no (TAC_PROOF((["geometry",b;"mismatch",ASSUME(mk_neg match_tag)],gn),ASM_REWRITE_TAC[])) in
 let post=mk_cond(match_tag,el 2 y,el 2 n) and frame=mk_cond(match_tag,el 3 y,el 3 n) in
 let choose run pre facts =
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC pre THEN CONJ_TAC THENL
      [BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC facts;ACCEPT_TAC run] in
 GEN_ALL(DISCH guard(TAC_PROOF(([],list_mk_comb(h,[hd y;common;post;frame])),
   ASM_CASES_TAC match_tag THEN ASM_REWRITE_TAC[] THENL
    [choose accepted (el 1 y) [ASSUME match_tag];
     choose rejected (el 1 n) []])));;

let SNOW_TRANSPORT_VERDICT_GEOMETRY =
 let guard,_=dest_imp(concl(SPEC_ALL CANDIDATE_SNOW_TRANSPORT_OPEN_VERDICT)) in
 let fixed=[`word 0x40000b0:int64`,`outer:int64`;`word 0x5000000:int64`,`dst:int64`;
     `word_add (word 0x6000000)(word len):int64`,`tag:int64`;`word 0x7000000:int64`,`ad:int64`;
     `word 0x8000000:int64`,`result:int64`] in
 let one n a=vsubst[mk_small_numeral n,`len:num`;mk_small_numeral a,`alen:num`] (vsubst fixed guard) in
 GEN_ALL(prove(list_mk_conj[one 1 0;one 65 33;one 16401 0;one 65519 0],
   REWRITE_TAC[aead_poly_decrypt_tag_layout;chacha20_stream_geometry;chacha20_bulk_address;
      chacha20_counter;chacha20_ietf_state;ALLPAIRS;ALL;APPEND;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]));;
