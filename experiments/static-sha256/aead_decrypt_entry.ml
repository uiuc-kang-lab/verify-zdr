(* The decryptor has the original ciphertext at the rejection branch,
   and still has it when it calls the stream cipher on a valid tag. *)
let CANDIDATE_AEAD_DECRYPT_AUTH_ROUTE_BUFFER =
 let th=SPEC_ALL CANDIDATE_AEAD_DECRYPT_AUTH_ROUTE_KEY in let g,e=dest_imp(concl th) in
 let op,args=strip_comb e in let frame=el 3 args in
 let keep=`\s:armstate. read(memory :> bytes(ct,clen)) s = cipher` in
 let inv=ISPECL(args@[keep]) ENSURES_FRAME_INVARIANT in
 let memareas=`[(word_sub sp (word 80):int64,80);(sp:int64,80);(sp,16);
                (word_add (obj:int64) (word 36),20);(word_add(word_sub sp (word 16))(word 12),1)]` in
 let same=INST[`ct:int64`,`p:int64`;`clen:num`,`n:num`]
    (dalek_framed_read frame [SOME_FLAGS] memareas `memory :> bytes(p:int64,n:num)` `n:num`) in
 let stable=TAC_PROOF((["layout",ASSUME g],fst(dest_conj(fst(dest_imp(concl inv))))),
    BETA_TAC THEN MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[aead_poly_decrypt_tag_layout;ALLPAIRS;ALL;APPEND]) THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MP_TAC same THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS;ALL];ASM_REWRITE_TAC[] THEN MESON_TAC[]]) in
 let kept=BETA_RULE(MATCH_MP inv (CONJ stable (MP th(ASSUME g)))) in
 let _,ka=strip_comb(concl kept) in
 let stronger=prove(mk_imp(concl kept,list_mk_comb(op,[hd args;el 1 args;el 2 ka;frame])),
    MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN REWRITE_TAC[SUBSUMED_REFL] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
 GEN_ALL(DISCH g(MP stronger kept));;

(* The linked preheader admits plaintext lengths through 0x3fffffffbf.
   Larger lengths take the separate early-error branch. *)
let CANDIDATE_AEAD_DECRYPT_AUTH_ENTRY = prove
 (`!pc sp obj ad alen ct clen tag lr.
   aligned 16 sp /\ clen<=0x3fffffffbf /\ nonoverlapping(sp,176)(word pc,964)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s=word pc /\
         read SP s=word_add sp (word 176) /\ read X30 s=lr /\
         C_ARGUMENTS [obj;ad;word alen;ct;word clen;tag] s)
    (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s=word(pc+160) /\
         read SP s=sp /\ read X19 s=obj /\ read X20 s=word clen /\ read X21 s=ct /\
         read X22 s=tag /\ read X23 s=word alen /\ read X24 s=ad /\ read X2 s=word alen /\
         read X29 s=word_add sp (word 80) /\ read(memory :> bytes64(word_add sp (word 88))) s=lr)
    (MAYCHANGE[PC;SP;X8;X19;X20;X21;X22;X23;X24;X29] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE[memory :> bytes(sp,176)] ,, MAYCHANGE[events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN
  SUBGOAL_THEN `val(word clen:int64)=clen` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `clen<=0x3fffffffbf ==> clen<2 EXP 64`];ALL_TAC] THEN
  SUBGOAL_THEN `~(274877906879<=clen /\
       ~(val(word_sub (word clen:int64)(word 274877906879))=0))` ASSUME_TAC THENL
   [ASM_CASES_TAC `clen=274877906879` THEN ASM_REWRITE_TAC[WORD_SUB_REFL;VAL_WORD_0] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC AEAD_DETACHED_DECRYPT_EXEC (1--18) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let aead_poly_decrypt_entry_layout = new_definition
 `aead_poly_decrypt_entry_layout pc sp obj ad alen ct clen tag <=>
   aead_poly_decrypt_tag_layout pc sp obj ad alen ct clen [(tag,16)] /\
   ALLPAIRS nonoverlapping [(sp:int64,176)]
    [(word pc,964);(word(pc+2464),292);(word(pc+2812),8);(word(pc+298224),128);(word(pc+297824),188);
     (word(pc+2756),56);(word(pc+2820),292);(word(pc+7784),20);(obj,56);(ad,alen);(ct,clen);(tag,16)]`;;

let CANDIDATE_AEAD_DECRYPT_AUTHENTICATE =
 let incoming=SPEC_ALL CANDIDATE_AEAD_DECRYPT_AUTH_ENTRY and route=SPEC_ALL CANDIDATE_AEAD_DECRYPT_AUTH_ROUTE_BUFFER in
 let fields=aead_auth_region_all_fields route in
 let memory t=if aead_auth_image t then true else if not(is_eq t) then false else
   let f,args=strip_comb(lhs t) in if not(is_const f) then false else
   let n=fst(dest_const f) in n="aead_poly_limbs" || n="aead_poly_pad" || (n="read" && is_comb(hd args)) in
 let keep=filter memory fields and images=filter aead_auth_image fields in
 let limb i=if i=0 then `obj:int64` else vsubst[mk_small_numeral i,`i:num`] `word_add (obj:int64)(word i)` in
 let preserved=aead_auth_carry `[(sp:int64,176)]` incoming keep [] images
      [`ad:int64`,`alen:num`;`ct:int64`,`clen:num`] (map limb [0;4;8;12;16;20;24;28;32;36;40;44;48;52]) [`tag:int64`] in
 let all=aead_auth_region_chain preserved route in
 let rg,e=dest_imp(concl all) in let op,ea=strip_comb e in let s,p=dest_abs(el 1 ea) in
 let guard=`alen<2 EXP 63 /\ clen<=0x3fffffffbf /\ aead_poly_decrypt_entry_layout pc sp obj ad alen ct clen tag` in
 let geometry=prove(mk_imp(guard,rg),REWRITE_TAC[aead_poly_decrypt_entry_layout] THEN
    STRIP_TAC THEN SUBGOAL_THEN `clen<2 EXP 38` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[aead_poly_decrypt_tag_layout;ALLPAIRS;ALL;APPEND]) THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[aead_poly_decrypt_tag_layout;ALLPAIRS;ALL;APPEND] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC) in
 let rec flatten t=if is_conj t then flatten(lhand t) @ flatten(rand t) else [t] in
 let rec unique l=match l with []->[]|x::xs->x::unique(filter(fun t->not(aconv t x))xs) in
 let pre=mk_abs(s,list_mk_conj(unique(flatten p))) in
 let inputs=prove(mk_imp(e,list_mk_comb(op,[hd ea;pre;el 2 ea;el 3 ea])),MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN
   BETA_TAC THEN REWRITE_TAC[SUBSUMED_REFL] THEN CONJ_TAC THENL
    [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
 GEN_ALL(DISCH guard(MP inputs(MP all(MP geometry(ASSUME guard)))));;
