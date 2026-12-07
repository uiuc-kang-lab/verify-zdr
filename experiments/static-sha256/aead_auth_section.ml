(* Values which the detached caller uses after its full-block loop: the
   original message base, the aligned byte offset, its remainder and the
   code/data inputs for zero-padding that remainder. *)
let aead_poly_section full tail =
 let quantile ts=striplist dest_pair ts in
 let key=`key:int32#int32#int32#int32#int32` and initial=`h:int32#int32#int32#int32#int32` in
 let full=SPEC_ALL full in let fg,fe=dest_imp(concl full) in let _,fa=strip_comb fe in
 let _,fp=dest_abs(el 2 fa) in let exact=last(conjuncts fp) in let acc=rhs exact in
 let source=`data:int64` and remain=`tail:num` in

 let packed t=quantile(rhs(concl(aead_encrypt_expand t))) in
 let pt=SPECL ([`pc:num`;`sp:int64`;`obj:int64`;source;`word(16*n):int64`;`word(16*n+r):int64`;
                `r:num`;remain] @ packed key @ packed acc) tail in
 let pt=PURE_REWRITE_RULE[GSYM(aead_encrypt_expand key);GSYM(aead_encrypt_expand acc)] pt in
 let pg,pe=dest_imp(concl pt) in let _,pa=strip_comb pe in let s,pre=dest_abs(el 1 pa) in
 let needed=conjuncts pre in
 let keep=mk_abs(s,list_mk_conj(map (fun i -> el i needed) [4;5;6;8;9;10;11;12])) in
 let layout=mk_conj(fg,pg) in let evidence=ASSUME layout in let fguard,pguard=CONJ_PAIR evidence in
 let frame=el 3 fa in let flow=MP full fguard in
 let inv=ISPECL(fa@[keep]) ENSURES_FRAME_INVARIANT in
 let goal=fst(dest_conj(fst(dest_imp(concl inv)))) in
 let get_reg goal =
    let _,[comp;_]=strip_comb(lhs goal) in comp in
 let regread c=let rd st=list_mk_icomb "read" [c;st] in
   prove(mk_imp(list_mk_comb(frame,[`s:armstate`;`t:armstate`]),mk_eq(rd `t:armstate`,rd `s:armstate`)),
    REWRITE_TAC[MAYCHANGE;SOME_FLAGS;SEQ_ID;GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC) in
 let regs=map (fun t->regread(get_reg t)) (map (fun i->el i needed) [6;8;9;10;11]) in
 let areas=`[(word_add obj (word 36):int64,20)]` in
 let bytes=dalek_framed_read frame [SOME_FLAGS] areas `memory :> bytes(p:int64,k:num)` `k:num` in
 let mem addr n=INST[addr,`p:int64`;n,`k:num`] bytes in
 let sbytes=mem `word_add data (word(16*n)):int64` `r:num` in
 let setpc=rand(rator(el 4 needed)) and copypc=rand(rator(el 5 needed)) in
 let codebytes=[mem setpc `128`;mem copypc `188`;sbytes] in
 let rules=[AEAD_FINAL_CODE_IMAGE `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC;
            AEAD_FINAL_CODE_IMAGE `candidate_memset_mc:byte list` CANDIDATE_MEMSET_EXEC] in
 let stable=TAC_PROOF((["layout",evidence],goal),
   BETA_TAC THEN REWRITE_TAC rules THEN MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN STRIP_TAC THEN
   RULE_ASSUM_TAC(REWRITE_RULE[ALLPAIRS;ALL]) THEN REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
   MAP_EVERY (fun th->MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS;ALL];DISCH_TAC]) (regs@codebytes) THEN
   ASM_REWRITE_TAC[]) in
 let joined=BETA_RULE(MATCH_MP inv (CONJ stable flow)) in
 let fullpost=el 2(snd(strip_comb(concl joined))) in
 let padd=MP pt pguard in
 let after=let _,args=strip_comb(concl padd) in list_mk_comb(fst(strip_comb(concl padd)),[hd args;fullpost;el 2 args;el 3 args]) in
 let next=TAC_PROOF((["pad",padd],after),MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC(el 1 pa) THEN
   CONJ_TAC THENL [BETA_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];FIRST_ASSUM ACCEPT_TAC]) in
 GEN_ALL(DISCH layout (MATCH_MP ENSURES_TRANS (CONJ joined next)));;
let CANDIDATE_AEAD_ENCRYPT_AAD_SECTION=aead_poly_section CANDIDATE_AEAD_ENCRYPT_AAD_BLOCKS CANDIDATE_AEAD_ENCRYPT_AAD_PADDING;;
let CANDIDATE_AEAD_ENCRYPT_TEXT_SECTION=aead_poly_section CANDIDATE_AEAD_ENCRYPT_TEXT_BLOCKS CANDIDATE_AEAD_ENCRYPT_TEXT_PADDING;;
let CANDIDATE_AEAD_DECRYPT_AAD_SECTION=aead_poly_section CANDIDATE_AEAD_DECRYPT_AAD_BLOCKS CANDIDATE_AEAD_DECRYPT_AAD_PADDING;;
let CANDIDATE_AEAD_DECRYPT_TEXT_SECTION=aead_poly_section CANDIDATE_AEAD_DECRYPT_TEXT_BLOCKS CANDIDATE_AEAD_DECRYPT_TEXT_PADDING;;

let aead_poly_section_length section =
 let full=`len DIV 16` and rem=`len MOD 16` in
 let cutoff=`2 EXP (128*(len DIV 16))` in
 let high=mk_binop `(DIV)` `value:num` cutoff and low=mk_binop `(MOD)` `value:num` cutoff in
 let raw=INST[rem,`r:num`;full,`n:num`;low,`input:num`;high,`tail:num`] (SPEC_ALL section) in
 let divs=REWRITE_RULE[ARITH] (SPECL [`n:num`;`16`] DIVISION) in
 let part=GEN `n:num` (SYM(CONV_RULE (RAND_CONV (LAND_CONV(REWR_CONV MULT_SYM))) (CONJUNCT1 divs))) in
 let guard,execution=dest_imp(concl raw) in let op,args=strip_comb execution in
 let s,pre=dest_abs(el 1 args) and _,post=dest_abs(el 2 args) in
 let fs=conjuncts pre in let first=el 7 fs and last=last fs in
 let pre=mk_abs(s,list_mk_conj (filter(fun tm-> tm<>first && tm<>last) fs @
      [`read (memory :> bytes(data,len)) (s:armstate)=value`])) in
 let post=mk_abs(s,rhs(concl(REWRITE_CONV[AEAD_POLY_PADDED_VALUE] post))) in
 let gs=conjuncts guard in
 let small=`len<2 EXP 64` in let keep=el 1 gs::snd(chop_list 4 gs) in
 let extra=mk_conj(small,list_mk_conj keep) in
 let goal=mk_imp(extra,list_mk_comb(op,[hd args;pre;post;el 3 args])) in
 GEN_ALL(prove(goal,STRIP_TAC THEN MP_TAC raw THEN ANTS_TAC THENL
  [ASM_REWRITE_TAC[part] THEN ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;MOD_LT_EQ;ARITH_RULE `0<16`] THEN
   REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC; MATCH_ACCEPT_TAC(GEN `n:num`(CONJUNCT2 divs)); MP_TAC(SPEC `len:num` part) THEN ASM_ARITH_TAC];
   MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[part] THEN
    MP_TAC(SPECL [`data:int64`;`16*(len DIV 16)`;`len MOD 16`;`value:num`;`s:armstate`] AEAD_POLY_SEGMENT_SPLIT) THEN
    ASM_REWRITE_TAC[part;ARITH_RULE `8*(16*n)=128*n`] THEN MESON_TAC[];
    CONJ_TAC THENL [REWRITE_TAC[SUBSUMED_REFL];REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[AEAD_POLY_PADDED_VALUE]]]]));;
let CANDIDATE_AEAD_ENCRYPT_AAD_LENGTH_SECTION=aead_poly_section_length CANDIDATE_AEAD_ENCRYPT_AAD_SECTION;;
let CANDIDATE_AEAD_ENCRYPT_TEXT_LENGTH_SECTION=aead_poly_section_length CANDIDATE_AEAD_ENCRYPT_TEXT_SECTION;;
let CANDIDATE_AEAD_DECRYPT_AAD_LENGTH_SECTION=aead_poly_section_length CANDIDATE_AEAD_DECRYPT_AAD_SECTION;;
let CANDIDATE_AEAD_DECRYPT_TEXT_LENGTH_SECTION=aead_poly_section_length CANDIDATE_AEAD_DECRYPT_TEXT_SECTION;;
