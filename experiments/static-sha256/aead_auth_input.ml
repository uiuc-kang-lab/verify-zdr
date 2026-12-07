(* For lengths below one block the caller branches before setting X1 and
   its full-loop byte counter. The padding call uses the original input
   pointer instead. Allow arbitrary values in those two unused registers. *)
let aead_poly_section_incoming section padding =
 let run=SPEC_ALL section in let g,ens=dest_imp(concl run) in let op,args=strip_comb ens in
 let s,pre=dest_abs(el 1 args) in let fields=conjuncts pre in
 let regs=map (fun i->el i fields) [5;6] in
 let pre=mk_abs(s,list_mk_conj(filter(fun tm->not(mem tm regs)) fields @
       [mk_imp(`16<=len`,list_mk_conj regs)])) in
 let goal=mk_imp(g,list_mk_comb(op,[hd args;pre;el 2 args;el 3 args])) in
 let key=`key:int32#int32#int32#int32#int32` and h=`h:int32#int32#int32#int32#int32` in
 let packed t=striplist dest_pair(rhs(concl(aead_encrypt_expand t))) in
 let tail=SPECL([`pc:num`;`sp:int64`;`obj:int64`;`data:int64`;`word 0:int64`;`word len:int64`;
          `len:num`;`value:num`] @ packed key @ packed h) padding in
 let tail=PURE_REWRITE_RULE[GSYM(aead_encrypt_expand key);GSYM(aead_encrypt_expand h)]tail in
 let rew=[ADD_CLAUSES;MULT_CLAUSES;aead_poly_padded_words;aead_poly_words;ARITH_RULE `128*0=0`;EXP;DIV_1;APPEND;poly1305_blocks;
          ARITH_RULE `16*0=0`;WORD_ADD_0] in
 GEN_ALL(prove(goal,DISCH_TAC THEN ASM_CASES_TAC `16<=len` THENL
  [MP_TAC(MP run (ASSUME g)) THEN MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN
   ASM_REWRITE_TAC[SUBSUMED_REFL] THEN MESON_TAC[];
   SUBGOAL_THEN `len<16 /\ len DIV 16=0 /\ len MOD 16=len /\ val(word len:int64)=len` STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[DIV_LT;MOD_LT;VAL_WORD;DIMINDEX_64;ARITH_RULE `~(16<=len) ==> len<16`;
                  ARITH_RULE `~(16<=len) ==> len<2 EXP 64`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
   MP_TAC tail THEN ANTS_TAC THENL
    [RULE_ASSUM_TAC(REWRITE_RULE[ALLPAIRS;ALL]) THEN REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
     RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `len DIV 16=0`;ASSUME `len MOD 16=len`;MULT_CLAUSES;WORD_ADD_0]) THEN
     ASM_SIMP_TAC[ALLPAIRS;ALL;WORD_ADD_0;MOD_LT];
     MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN CONJ_TAC THENL
      [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC rew;
       CONJ_TAC THENL
        [MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN REWRITE_TAC[SUBSUMED_REFL;SOME_FLAGS] THEN SUBSUMED_ID_MAYCHANGE_TAC;
         REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC rew THEN TRY COND_CASES_TAC THEN ASM_REWRITE_TAC rew]]]]));;
let CANDIDATE_AEAD_ENCRYPT_AAD_INCOMING=aead_poly_section_incoming CANDIDATE_AEAD_ENCRYPT_AAD_LENGTH_SECTION CANDIDATE_AEAD_ENCRYPT_AAD_PADDING;;
let CANDIDATE_AEAD_ENCRYPT_TEXT_INCOMING=aead_poly_section_incoming CANDIDATE_AEAD_ENCRYPT_TEXT_LENGTH_SECTION CANDIDATE_AEAD_ENCRYPT_TEXT_PADDING;;
let CANDIDATE_AEAD_DECRYPT_AAD_INCOMING=aead_poly_section_incoming CANDIDATE_AEAD_DECRYPT_AAD_LENGTH_SECTION CANDIDATE_AEAD_DECRYPT_AAD_PADDING;;
let CANDIDATE_AEAD_DECRYPT_TEXT_INCOMING=aead_poly_section_incoming CANDIDATE_AEAD_DECRYPT_TEXT_LENGTH_SECTION CANDIDATE_AEAD_DECRYPT_TEXT_PADDING;;

let aead_poly_section_from_length_check prep section =
 let left=SPEC_ALL prep and right=SPEC_ALL section in
 let ga,l=dest_imp(concl left) and gb,r=dest_imp(concl right) in
 let op,la=strip_comb l and _,ra=strip_comb r in
 let s,rp=dest_abs(el 1 ra) in let fields=conjuncts rp in
 let keep=mk_abs(s,list_mk_conj(map(fun i->el i fields)[1;2;4;5;6;7;8;9;14])) in
 let width,layout=dest_conj gb in
 let guard=mk_conj(ga,layout) in let a,geometry=CONJ_PAIR(ASSUME guard) in
 let b=CONJ (MP (ARITH_RULE(mk_imp(ga,width))) a) geometry in
 let action=el 3 la in
 let unchanged c =
  let rd st=list_mk_icomb "read" [c;st] in
  prove(mk_imp(list_mk_comb(action,[`s:armstate`;`t:armstate`]),mk_eq(rd `t:armstate`,rd `s:armstate`)),
   REWRITE_TAC[MAYCHANGE;SOME_FLAGS;SEQ_ID;GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
   CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN
   REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC) in
 let inv=ISPECL(la@[keep]) ENSURES_FRAME_INVARIANT in
 let survive=prove(fst(dest_conj(fst(dest_imp(concl inv)))),
   BETA_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;aead_poly_limbs;READ_COMPONENT_COMPOSE] THEN
   MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN STRIP_TAC THEN
   MAP_EVERY (fun c->MP_TAC(unchanged c) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) [`memory`;`SP`;`X19`] THEN
   ASM_REWRITE_TAC[]) in
 let ready=BETA_RULE(MATCH_MP inv (CONJ survive (MP left a))) in
 let mid=el 2 (snd(strip_comb(concl ready))) in let sub=MP right b in
 let part=SYM(CONV_RULE (RAND_CONV (LAND_CONV(REWR_CONV MULT_SYM)))
    (CONJUNCT1 (REWRITE_RULE[ARITH] (SPECL [`len:num`;`16`] DIVISION)))) in
 let next=prove(mk_imp(concl sub,list_mk_comb(op,[hd ra;mid;el 2 ra;el 3 ra])),
   MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN REWRITE_TAC[SUBSUMED_REFL] THEN
   CONJ_TAC THENL
    [X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN ASM_REWRITE_TAC[part;REWRITE_RULE[ARITH](SPECL [`len:num`;`16`] DIV_EQ_0)] THEN
     ASM_MESON_TAC[];
     REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
 GEN_ALL(DISCH guard(MATCH_MP ENSURES_TRANS (CONJ ready (MP next sub))));;
let CANDIDATE_AEAD_ENCRYPT_AAD_PADDED_INPUT=
 aead_poly_section_from_length_check CANDIDATE_AEAD_ENCRYPT_AAD_START CANDIDATE_AEAD_ENCRYPT_AAD_INCOMING;;
let CANDIDATE_AEAD_ENCRYPT_TEXT_PADDED_INPUT=
 aead_poly_section_from_length_check CANDIDATE_AEAD_ENCRYPT_TEXT_START CANDIDATE_AEAD_ENCRYPT_TEXT_INCOMING;;
let CANDIDATE_AEAD_DECRYPT_AAD_PADDED_INPUT=
 aead_poly_section_from_length_check CANDIDATE_AEAD_DECRYPT_AAD_START CANDIDATE_AEAD_DECRYPT_AAD_INCOMING;;
let CANDIDATE_AEAD_DECRYPT_TEXT_PADDED_INPUT=
 aead_poly_section_from_length_check CANDIDATE_AEAD_DECRYPT_TEXT_START CANDIDATE_AEAD_DECRYPT_TEXT_INCOMING;;

let aead_poly_section_residue machine =
 let vars,body=strip_forall(concl machine) in let guard,ens=dest_imp body in
 let op,args=strip_comb ens in let s,post=dest_abs(el 2 args) in
 let last_field=last(conjuncts post) in let stored=lhs last_field and limbs=rhs last_field in
 let math=ISPECL(snd(strip_comb limbs)) POLY1305_BLOCKS_MOD in let bounds,value=dest_imp(concl math) in
 let summary=subst [stored,limbs] value in
 let newpost=mk_abs(s,mk_conj(post,summary)) in
 let goal=list_mk_forall(vars,mk_imp(mk_conj(guard,bounds),
     list_mk_comb(op,[hd args;el 1 args;newpost;el 3 args]))) in
 prove(goal,REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
   MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 args) THEN CONJ_TAC THENL
    [BETA_TAC THEN X_GEN_TAC `s:armstate` THEN DISCH_THEN(fun th->
       CONJ_TAC THENL [ACCEPT_TAC th;REWRITE_TAC[last(CONJUNCTS th)] THEN MATCH_MP_TAC math THEN FIRST_ASSUM ACCEPT_TAC]);
     MATCH_MP_TAC(SPECL vars machine) THEN FIRST_ASSUM ACCEPT_TAC]);;
let CANDIDATE_AEAD_ENCRYPT_AAD_PADDED_INPUT_MOD=
 aead_poly_section_residue CANDIDATE_AEAD_ENCRYPT_AAD_PADDED_INPUT;;
let CANDIDATE_AEAD_ENCRYPT_TEXT_PADDED_INPUT_MOD=
 aead_poly_section_residue CANDIDATE_AEAD_ENCRYPT_TEXT_PADDED_INPUT;;
let CANDIDATE_AEAD_DECRYPT_AAD_PADDED_INPUT_MOD=
 aead_poly_section_residue CANDIDATE_AEAD_DECRYPT_AAD_PADDED_INPUT;;
let CANDIDATE_AEAD_DECRYPT_TEXT_PADDED_INPUT_MOD=
 aead_poly_section_residue CANDIDATE_AEAD_DECRYPT_TEXT_PADDED_INPUT;;
