(* Discard the 129-byte stream snapshot used internally at authentication.
   No public outcome or geometry refers to this auxiliary variable. *)
let snow_verdict_for_dispatch =
 let rule=INST[`word_add (wire:int64) (word len)`,`tag:int64`] (SPEC_ALL CANDIDATE_SNOW_TRANSPORT_OPEN_VERDICT) in
 let guard,e=dest_imp(concl rule) in let h,a=strip_comb e in let s,p=dest_abs(el 1 a) in
 let aux=`stream:num` in let field=find_term(fun t->is_eq t && aconv(rhs t)aux)p in
 if exists(vfree_in aux)[guard;el 2 a;el 3 a] then failwith "public stream snapshot escapes" else
 let pre=mk_abs(s,rand(concl(REWRITE_CONV[](subst[`T`,field]p)))) in
 let here=vsubst[`x:armstate`,s](lhs field) in let step=INST[here,aux](MP rule (ASSUME guard)) in
 DISCH guard(TAC_PROOF(([],list_mk_comb(h,[hd a;pre;el 2 a;el 3 a])),
   REWRITE_TAC[ensures] THEN X_GEN_TAC `x:armstate` THEN DISCH_TAC THEN
   MATCH_MP_TAC(SPEC `x:armstate` (REWRITE_RULE[ensures]step)) THEN
   BETA_TAC THEN REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN ASM_REWRITE_TAC[]));;

let snow_public_norm = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0];;

let snow_public_dispatch =
 let fields=[`0xb41eac`,`pc:num`;`outer:int64`,`sp:int64`;`word len:int64`,`n:int64`;
    `word alen:int64`,`alen:int64`;`wire:int64`,`cipher:int64`;
    `word 0x6b20657479622d323320646e61707865:int128`,`sigma:int128`;
    `word_subword (key:int256) (0,128):int128`,`lo:int128`;
    `word_subword (key:int256) (128,128):int128`,`hi:int128`;`word 0:int32`,`prefix:int32`] in
 snow_public_norm(REWRITE_RULE[C_ARGUMENTS](INST fields(SPEC_ALL CANDIDATE_SNOW_TRANSPORT_DETACHED_DISPATCH)));;

let snow_public_stream_words =
 let right=snow_public_norm snow_verdict_for_dispatch in
 let fields=aead_auth_region_all_fields right and s=`s:armstate` in
 let core_reads=filter(fun t->match snow_open_byte_field t with
   |Some(addr,n)->is_numeral n && (dest_small_numeral n=4 || dest_small_numeral n=1) && vfree_in `outer:int64` addr |None->false)fields in
 let left=snd(dest_abs(el 2(snd(strip_comb(snd(dest_imp(concl snow_public_dispatch))))))) in
 let raw=filter(fun t->is_eq t && (vfree_in `key:int256` t || vfree_in `nonce:int64` t ||
        can(find_term(fun x->aconv x `word 0x6b20657479622d323320646e61707865:int128`))t)) (conjuncts left) in
 let cursor=find_term(fun t->is_eq t && type_of(rhs t)=`:byte`)left in
 if length raw<>4 || length core_reads<>17 then failwith "native stream word count" else
 prove(mk_imp(list_mk_conj(raw@[cursor]),list_mk_conj core_reads),
  DISCH_THEN(fun a->let inputs=CONJUNCTS a in
    MAP_EVERY(fun th->STRIP_ASSUME_TAC(CONV_RULE(READ_MEMORY_SPLIT_CONV 2 THENC
       REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THENC NUM_REDUCE_CONV THENC
       DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV THENC WORD_REDUCE_CONV)th)) (butlast inputs) THEN ASSUME_TAC(last inputs)) THEN
  REWRITE_TAC[GSYM SNOW_OPEN_SLOT8;GSYM SNOW_OPEN_SLOT32;chacha20_ietf_state;FST;SND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

(* Materialize the initialized core and preserve the rest of the detached
   precondition across the wrapper stores. Inactive cache bytes are free. *)
let CANDIDATE_SNOW_OPEN_FROM_POLY_INIT =
 let right=snow_public_norm snow_verdict_for_dispatch in
 let g,e=dest_imp(concl snow_public_dispatch) in let h,a=strip_comb e in
 let s,p=dest_abs(el 2 a) in let words=rand(concl snow_public_stream_words) in
 let left=DISCH g(TAC_PROOF(([],list_mk_comb(h,[hd a;el 1 a;mk_abs(s,mk_conj(p,words));el 3 a])),
   MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 a) THEN CONJ_TAC THENL
    [BETA_TAC THEN X_GEN_TAC s THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC snow_public_stream_words THEN ASM_REWRITE_TAC[];
     ACCEPT_TAC(MP snow_public_dispatch(ASSUME g))])) in
 let ended=conjuncts p @ conjuncts words in
 let carry=setify(filter(fun t->not(exists(aconv t)ended))(aead_auth_region_all_fields right)) in
 let images=filter aead_auth_image carry in
 let mem=mapfilter(fun t->match snow_open_byte_field t with Some x->x |None->failwith "not bytes")carry in
 let syntax=rand(concl(CONV_RULE(RAND_CONV (DEPTH_CONV NUM_ADD_CONV))
    (REWRITE_CONV[aead_poly_pad;aead_poly_limbs] (list_mk_conj carry)))) in
 let mem_ptr ty t=let f,l=strip_comb t in if fst(dest_const f)="read" then
      let c,q=dest_comb(rand(hd l)) in if aconv c ty then q else failwith "different memory field"
    else failwith "not a read" in
 let addresses ty=map (mem_ptr ty)(find_terms(can(mem_ptr ty))syntax) in
 let writes=`[(word_add outer (word 188):int64,132);(word_add outer (word 368),4);
              (word_add outer (word 448),1);(word_add outer (word 464),32)]` in
 let kept=aead_auth_carry writes left carry [] images mem (addresses `bytes32`) (addresses `bytes128`) in
 GEN_ALL(snow_open_chain kept right);;
