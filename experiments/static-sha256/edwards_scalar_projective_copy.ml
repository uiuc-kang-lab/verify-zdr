(* The seven vector moves plus the final 64-bit word carry all fifteen
   radix-51 limbs, including the vectors crossing a field boundary. *)
let edwards_scalar_projective_at = new_definition
 `edwards_scalar_projective_at ptr (x,y,z) s <=>
   dalek_field51_at ptr x s /\ dalek_field51_at (word_add ptr (word 40)) y s /\
   dalek_field51_at (word_add ptr (word 80)) z s`;;
let edwards_scalar_short_word = new_definition
 `edwards_scalar_short_word (x,y,z) i:int64=word(if i<5 then x i else if i<10 then y(i-5) else z(i-10))`;;
let edwards_scalar_short_pair = new_definition
 `edwards_scalar_short_pair q i:int128=word_join(edwards_scalar_short_word q (2*i+1))(edwards_scalar_short_word q (2*i))`;;
let edwards_scalar_projective_copy src dst =
 let q=`(x,y,z):(num->num)#(num->num)#(num->num)` and s=`s:armstate` and sp=`sp:int64` in
 let pairs=mk_comb(`edwards_scalar_short_pair`,q) and last=list_mk_comb(`edwards_scalar_short_word`,[q;`14`]) in
 let at i=list_mk_comb(`edwards_scalar_projective_at`,[edwards_select_offset sp i;q;s])
 and words i=list_mk_comb(`edwards_scalar_projective_words`,[sp;mk_small_numeral i;pairs;last;s]) in
 let defs=[edwards_scalar_projective_at;edwards_scalar_projective_words;edwards_scalar_short_pair;
  edwards_scalar_short_word;DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS;ARITH;WORD_ADD_0] in
 let before=GEN_ALL(prove(mk_imp(at src,words src),REWRITE_TAC defs THEN STRIP_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC([el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)]@defs) THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH])) in
 let after=GEN_ALL(prove(mk_imp(words dst,at dst),REWRITE_TAC defs THEN STRIP_TAC THEN
  FIRST_ASSUM(fun h->if is_forall(concl h) then MAP_EVERY(fun i->
   let eq=REWRITE_RULE defs(SPEC(mk_small_numeral i)h) in
   STRIP_ASSUME_TAC(REWRITE_RULE defs(MATCH_MP EDWARDS_VECTOR_HALVES eq)))(0--6) else failwith "vector moves") THEN
  ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH])) in
 before,after;;
let CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_DOUBLE_CALL =
 let s=`s:armstate` and q=`(x,y,z):(num->num)#(num->num)#(num->num)` in
 let pairs=mk_comb(`edwards_scalar_short_pair`,q) and top=list_mk_comb(`edwards_scalar_short_word`,[q;`14`]) in
 let th=INST[pairs,`v:num->int128`;top,`last:int64`](SPEC_ALL CANDIDATE_EDWARDS_SCALAR_FOUR_DOUBLE_CALLS) in
 let g,more=dest_imp(concl th) in let geom,e=dest_imp more in let h,v=strip_comb e in
 let guard=mk_conj(g,geom) in let ctx=ASSUME guard in let run=MP(MP th(CONJUNCT1 ctx))(CONJUNCT2 ctx) in
 let change ptr t=let _,b=dest_abs t in let facts=conjuncts b in
    mk_abs(s,list_mk_conj(butlast facts @ [list_mk_comb(`edwards_scalar_projective_at`,[edwards_select_offset `sp:int64` ptr;q;s])])) in
 let before,after=edwards_scalar_projective_copy 1792 1344 in
 GEN_ALL(prove(mk_imp(guard,list_mk_comb(h,[hd v;change 1792(el 1 v);change 1344(el 2 v);el 3 v])),DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN MAP_EVERY EXISTS_TAC[el 1 v;el 2 v] THEN BETA_TAC THEN
  CONJ_TAC THENL[GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[before];ALL_TAC] THEN
  CONJ_TAC THENL[GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[after];ACCEPT_TAC run]));;
