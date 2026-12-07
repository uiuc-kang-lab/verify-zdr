let CANDIDATE_AEAD_DECRYPT_AUTH_TAG_WORD =
 let before=SPEC_ALL(aead_auth_compact_frame CANDIDATE_AEAD_DECRYPT_AUTH_INPUT) in
 let tuplety=`:int32#int32#int32#int32#int32` in let key=mk_var("key",tuplety) and pad=`pad:int32#int32#int32#int32` in
 let _,e=dest_imp(concl before) in let _,xs=strip_comb e in let _,q=dest_abs(el 2 xs) in
 let h=rhs(last(conjuncts q)) in
 let packed t=striplist dest_pair(rhs(concl(aead_encrypt_expand t))) in
 let finish=SPECL([`pc:num`;`sp:int64`;`obj:int64`] @ packed key @ packed h @ packed pad) CANDIDATE_AEAD_DECRYPT_FINAL_TAG in
 let finish=PURE_REWRITE_RULE(map (GSYM o aead_encrypt_expand)[key;h;pad]) finish in
 let imgs=filter aead_auth_image(aead_auth_region_all_fields finish) in
 let extras=[`read X19 (s:armstate)=obj`;`read SP (s:armstate)=sp`;`read X29(s:armstate)=word_add sp (word 80)`;
     mk_eq(`aead_poly_limbs obj 16 (s:armstate)`,key);mk_eq(`aead_poly_pad obj (s:armstate)`,pad)] in
 let add n=if n=0 then `obj:int64` else vsubst[mk_small_numeral n,`i:num`] `word_add (obj:int64)(word i)` in
 let all=aead_auth_carry aead_auth_update_areas before (imgs@extras) [`X19`;`SP`;`X29`] imgs [] (map add [0;4;8;12;16;20;24;28;32]) [] in
 GEN_ALL(aead_auth_region_chain all finish);;

let aead_rfc8439_auth_tag = new_definition
 `aead_rfc8439_auth_tag key h pad alen aad clen cipher =
    (poly1305_reference (poly1305_num(poly1305_limbvals key)) (aead_poly_auth_words alen aad clen cipher)
        (poly1305_num(poly1305_limbvals h) MOD (2 EXP 130-5)) + val(poly1305_pack pad)) MOD 2 EXP 128`;;

let AEAD_RFC8439_AUTH_TAG = prove
 (`!key h pad alen aad clen cipher.
    poly1305_r_bound(poly1305_limbvals key) /\ poly1305_h_bound(poly1305_limbvals h) ==>
    val(poly1305_pad_add(poly1305_finish_words(poly1305_blocks key (aead_poly_auth_words alen aad clen cipher) h)) pad) =
    aead_rfc8439_auth_tag key h pad alen aad clen cipher`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`key:int32#int32#int32#int32#int32`;`aead_poly_auth_words alen aad clen cipher`;`h:int32#int32#int32#int32#int32`]
      POLY1305_BLOCKS_MOD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[POLY1305_TAG_VALUE;aead_rfc8439_auth_tag]);;

let CANDIDATE_AEAD_DECRYPT_AUTH_TAG =
 let th=SPEC_ALL CANDIDATE_AEAD_DECRYPT_AUTH_TAG_WORD in
 let g,e=dest_imp(concl th) in let op,xs=strip_comb e in let s,q=dest_abs(el 2 xs) in
 let snapshot=last(conjuncts q) in let tag=SPEC_ALL AEAD_RFC8439_AUTH_TAG in
 let b,value=dest_imp(concl tag) in let public=mk_abs(s,mk_conj(q,subst[lhs snapshot,rhs snapshot]value)) in
 let guard=mk_conj(g,b) in let a,b=CONJ_PAIR(ASSUME guard) in
 GEN_ALL(DISCH guard(TAC_PROOF((["word",MP th a;"rfc",MP tag b],list_mk_comb(op,[hd xs;el 1 xs;public;el 3 xs])),
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 xs) THEN CONJ_TAC THENL
    [BETA_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];FIRST_ASSUM ACCEPT_TAC])));;

let CANDIDATE_AEAD_DECRYPT_AUTH_ROUTE_WORD =
 let th=SPEC_ALL CANDIDATE_AEAD_DECRYPT_AUTH_TAG_WORD in
 let g,e=dest_imp(concl th) in let op,args=strip_comb e in let _,q=dest_abs(el 2 args) in
 let actual=rhs(last(conjuncts q)) and expected=`expected:int128` and address=`tag:int64` in
 let route=SPECL[`pc:num`;`obj:int64`;`ct:int64`;`word clen:int64`;mk_eq(actual,expected)] CANDIDATE_AEAD_TAG_ROUTE in
 let cmp=SPECL[`pc:num`;`sp:int64`;`word_add sp (word 64):int64`;address;actual;expected] CANDIDATE_AEAD_TAG_MATCH in
 let cmp=REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `64+16=80`] cmp in
 let main=`aligned_bytes_loaded (s:armstate) (word pc) aead_detached_decrypt_mc` and
     helper=`aligned_bytes_loaded (s:armstate) (word(pc+7784)) aead_black_box_mc` in
 let regs=[`read X19(s:armstate)=obj`;`read X20(s:armstate)=word clen`;`read X21(s:armstate)=ct`] in
 let regions=`[(word_sub sp (word 80):int64,80);(sp:int64,80);(sp,16);(word_add (obj:int64)(word 36),20)]` in
 let frame=`MAYCHANGE [SP;X18;X24;X25;X26;X27;X28;X29;X30] ,,
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE[memory :> bytes(word_sub sp (word 80):int64,80);memory :> bytes(sp:int64,80);
             memory :> bytes(sp:int64,16);memory :> bytes(word_add (obj:int64) (word 36),20)]` in
 let upper=prove(mk_binop `(subsumed):(armstate->armstate->bool)->(armstate->armstate->bool)->bool` (el 3 args) frame,
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC) in
 let tag=DISCH g(MATCH_MP ENSURES_FRAME_SUBSUMED (CONJ upper(MP th(ASSUME g)))) in
 let first=aead_auth_carry regions tag ([main;helper;`read X22(s:armstate)=tag`;
     `read(memory :> bytes128 tag)(s:armstate)=expected`]@regs) [`X22`;`X19`;`X20`;`X21`] [main;helper] [] [] [address] in
 let volatile=`[(word_add (word_sub sp (word 16)) (word 12):int64,1)]` in
 let compared=aead_auth_carry volatile cmp (main::regs) [`X19`;`X20`;`X21`] [main] [] [] [] in
 let endgate=aead_auth_region_chain compared (DISCH `T` route) in
 GEN_ALL(aead_auth_region_chain first endgate);;

let AEAD_RFC8439_AUTH_ACCEPT = prove
 (`!key h pad alen aad clen cipher expected.
    poly1305_r_bound(poly1305_limbvals key) /\ poly1305_h_bound(poly1305_limbvals h) ==>
    ((poly1305_pad_add(poly1305_finish_words(poly1305_blocks key (aead_poly_auth_words alen aad clen cipher) h)) pad = expected) <=>
      val expected = aead_rfc8439_auth_tag key h pad alen aad clen cipher)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM VAL_EQ] THEN
  ASM_SIMP_TAC[AEAD_RFC8439_AUTH_TAG;EQ_SYM_EQ]);;

let CANDIDATE_AEAD_DECRYPT_AUTH_ROUTE =
 let th=SPEC_ALL CANDIDATE_AEAD_DECRYPT_AUTH_ROUTE_WORD in
 let g,e=dest_imp(concl th) in let op,xs=strip_comb e in let s,post=dest_abs(el 2 xs) in
 let rule=SPEC_ALL AEAD_RFC8439_AUTH_ACCEPT in let bounds,decision=dest_imp(concl rule) in
 let guard=mk_conj(g,bounds) in let a,b=CONJ_PAIR(ASSUME guard) in
 let eq=MP rule b in let revised=mk_abs(s,subst[rhs decision,lhs decision]post) in
 GEN_ALL(DISCH guard (TAC_PROOF((["word",MP th a;"rfc",eq],list_mk_comb(op,[hd xs;el 1 xs;revised;el 3 xs])),
     MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 xs) THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[];FIRST_ASSUM ACCEPT_TAC])));;

let aead_poly_decrypt_tag_layout = new_definition
 `aead_poly_decrypt_tag_layout pc sp obj ad alen ct clen external <=>
   aligned 16 sp /\
   ALLPAIRS nonoverlapping [(word_sub (sp:int64) (word 80),80);(sp,80);(sp,16);
       (word_add(word_sub sp (word 16)) (word 12),1)]
      (APPEND [(word pc,964);(word(pc+2464),292);(word(pc+2812),8);(word(pc+298224),128);
               (word(pc+297824),188);(word(pc+2756),56);(word(pc+2820),292);(word(pc+7784),20);
               (obj,56);(ad,alen);(ct,clen)] external) /\
   ALLPAIRS nonoverlapping [(word_add obj (word 36),20)]
      (APPEND [(word pc,964);(word(pc+2464),292);(word(pc+2812),8);(word(pc+298224),128);
               (word(pc+297824),188);(word(pc+2756),56);(word(pc+2820),292);(word(pc+7784),20);
               (ad,alen);(ct,clen)] external)`;;

let aead_auth_public_layout th extra =
 let th=SPEC_ALL th in let g,e=dest_imp(concl th) in let op,args=strip_comb e in
 let guard=mk_conj(`alen<2 EXP 63 /\ clen<2 EXP 38`,mk_conj(
   vsubst[extra,`items:(int64#num)list`] `aead_poly_decrypt_tag_layout pc sp obj ad alen ct clen items`,
   `poly1305_r_bound(poly1305_limbvals key) /\ poly1305_h_bound(poly1305_limbvals h)`)) in
 let stable=prove(mk_imp(guard,g),REWRITE_TAC[aead_poly_decrypt_tag_layout;aead_poly_decrypt_auth_layout;ALLPAIRS;ALL;APPEND] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC) in
 let s,p=dest_abs(el 1 args) in
 let rec flatten t=if is_conj t then flatten(lhand t)@flatten(rand t) else [t] in
 let rec distinct l=match l with []->[]|x::xs->x::distinct(filter(fun y->not(aconv x y))xs) in
 let pre=mk_abs(s,list_mk_conj(distinct(flatten p))) in
 let logical=prove(mk_imp(e,list_mk_comb(op,[hd args;pre;el 2 args;el 3 args])),
    MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN REWRITE_TAC[SUBSUMED_REFL] THEN
    CONJ_TAC THENL[REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
 GEN_ALL(DISCH guard(MP logical(MP th(MP stable(ASSUME guard)))));;

let AEAD_RFC8439_AUTH_FROM_KEY = prove
 (`!raw pad alen aad clen cipher.
   aead_rfc8439_auth_tag (poly1305_key_words raw) (word 0,word 0,word 0,word 0,word 0)
       pad alen aad clen cipher =
    (poly1305_reference (val(poly1305_r raw)) (aead_poly_auth_words alen aad clen cipher) 0 +
      val(poly1305_pack pad)) MOD 2 EXP 128`,
  REWRITE_TAC[aead_rfc8439_auth_tag;POLY1305_KEY_WORDS_VALUE;poly1305_limbvals;poly1305_num;
              VAL_WORD_0;MULT_CLAUSES;ADD_CLAUSES;MOD_0]);;

let aead_auth_from_key theorem =
 let key=`key:int32#int32#int32#int32#int32` and h=`h:int32#int32#int32#int32#int32` in
 let zero=`(word 0:int32,word 0:int32,word 0:int32,word 0:int32,word 0:int32)` in
 let bound=prove(mk_comb(`poly1305_h_bound`,mk_comb(`poly1305_limbvals`,zero)),
    REWRITE_TAC[poly1305_limbvals;poly1305_h_bound;VAL_WORD_0] THEN CONV_TAC NUM_REDUCE_CONV) in
 GEN_ALL(REWRITE_RULE[POLY1305_KEY_WORDS_VALUE;bound;AEAD_RFC8439_AUTH_FROM_KEY]
      (INST[`poly1305_key_words raw`,key;zero,h](SPEC_ALL theorem)));;

let CANDIDATE_AEAD_DECRYPT_AUTH_TAG_KEY =
 aead_auth_from_key(aead_auth_public_layout CANDIDATE_AEAD_DECRYPT_AUTH_TAG `[]:(int64#num)list`);;
let CANDIDATE_AEAD_DECRYPT_AUTH_ROUTE_KEY =
 aead_auth_from_key(aead_auth_public_layout CANDIDATE_AEAD_DECRYPT_AUTH_ROUTE `[(tag:int64,16)]`);;
