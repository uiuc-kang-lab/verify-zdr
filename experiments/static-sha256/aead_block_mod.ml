(* The same ordering of full blocks as RFC 8439 section 2.5.1. *)
let aead_poly_words = new_recursive_definition num_RECURSION
 `(!input. aead_poly_words 0 input = []) /\
   (!n input. aead_poly_words (SUC n) input =
        CONS (word input:int128) (aead_poly_words n (input DIV 2 EXP 128)))`;;

let AEAD_POLY_CHUNKS_BLOCKS = prove
 (`!n input key h. aead_poly_chunks n input key h = poly1305_blocks key (aead_poly_words n input) h`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[aead_poly_chunks;aead_poly_words;poly1305_blocks]);;

let AEAD_POLY_CHUNKS_MOD = prove
 (`!n input key h. poly1305_r_bound(poly1305_limbvals key) /\ poly1305_h_bound(poly1305_limbvals h) ==>
   poly1305_h_bound(poly1305_limbvals(aead_poly_chunks n input key h)) /\
   poly1305_num(poly1305_limbvals(aead_poly_chunks n input key h)) MOD (2 EXP 130 - 5) =
    poly1305_reference (poly1305_num(poly1305_limbvals key)) (aead_poly_words n input)
     (poly1305_num(poly1305_limbvals h) MOD (2 EXP 130 - 5))`,
  REWRITE_TAC[AEAD_POLY_CHUNKS_BLOCKS] THEN MESON_TAC[POLY1305_BLOCKS_MOD]);;
(* Read the reduced Poly1305 value back from the native accumulator after
   every complete 16-byte input block has been processed. *)
let aead_poly_numeric machine =
 let vars,body=strip_forall(concl machine) in let guard,ens=dest_imp body in
 let op,args=strip_comb ens in let s,post=dest_abs(el 2 args) in
 let last_field=last(conjuncts post) in let stored=lhs last_field and limbs=rhs last_field in
 let math=SPEC_ALL AEAD_POLY_CHUNKS_MOD in let bounds,value=dest_imp(concl math) in
 let summary=subst [stored,limbs] value in
 let newpost=mk_abs(s,mk_conj(post,summary)) in
 let goal=list_mk_forall(vars,mk_imp(mk_conj(guard,bounds),
     list_mk_comb(op,[hd args;el 1 args;newpost;el 3 args]))) in
 prove(goal,REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
   MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 args) THEN CONJ_TAC THENL
    [BETA_TAC THEN X_GEN_TAC `s:armstate` THEN DISCH_THEN(fun th->
       CONJ_TAC THENL [ACCEPT_TAC th;REWRITE_TAC[last(CONJUNCTS th)] THEN MATCH_MP_TAC math THEN FIRST_ASSUM ACCEPT_TAC]);
     MATCH_MP_TAC(SPECL vars machine) THEN FIRST_ASSUM ACCEPT_TAC]);;
let CANDIDATE_AEAD_ENCRYPT_AAD_BLOCKS_MOD=aead_poly_numeric CANDIDATE_AEAD_ENCRYPT_AAD_BLOCKS;;
let CANDIDATE_AEAD_ENCRYPT_TEXT_BLOCKS_MOD=aead_poly_numeric CANDIDATE_AEAD_ENCRYPT_TEXT_BLOCKS;;
let CANDIDATE_AEAD_DECRYPT_AAD_BLOCKS_MOD=aead_poly_numeric CANDIDATE_AEAD_DECRYPT_AAD_BLOCKS;;
let CANDIDATE_AEAD_DECRYPT_TEXT_BLOCKS_MOD=aead_poly_numeric CANDIDATE_AEAD_DECRYPT_TEXT_BLOCKS;;
