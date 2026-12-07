(* The RFC 8439 MAC appends the little-endian 64-bit byte lengths after
   padding the associated data and ciphertext to 16-byte boundaries. *)
let aead_poly_auth_words = new_definition
 `aead_poly_auth_words alen aad clen cipher = APPEND (aead_poly_padded_words alen aad)
    (APPEND (aead_poly_padded_words clen cipher) [word_join (word clen:int64) (word alen:int64):int128])`;;

let AEAD_POLY_AUTH_WORDS = prove
 (`!alen aad clen cipher key h.
     poly1305_block key (poly1305_blocks key (aead_poly_padded_words clen cipher)
            (poly1305_blocks key (aead_poly_padded_words alen aad) h))
            (word_join (word clen:int64) (word alen:int64)) =
     poly1305_blocks key (aead_poly_auth_words alen aad clen cipher) h`,
  REWRITE_TAC[aead_poly_auth_words;AEAD_POLY_BLOCKS_APPEND;poly1305_blocks]);;

let AEAD_POLY_PREFIX_DISJOINT = prove
 (`!a n src k m. nonoverlapping (a:int64,n) (src,k+m) ==> nonoverlapping (a,n) (src,k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN NONOVERLAPPING_TAC);;

let AEAD_POLY_TAIL_DISJOINT = prove
 (`!a n src k m. nonoverlapping (a:int64,n) (src,k+m) ==> nonoverlapping (a,n) (word_add src (word k),m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC AEAD_POLY_DISJOINT_SUFFIX THEN ASM_REWRITE_TAC[ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]
    (ASSUME `nonoverlapping (a:int64,n) (src,k+m)`)]);;

let CANDIDATE_AEAD_DECRYPT_PADDED_REGIONS =
 let tuplety=`:int32#int32#int32#int32#int32` in let h=mk_var("h",tuplety) and key=mk_var("key",tuplety) in
 let wordlen=`word alen:int64` and wordtext=`word clen:int64` in
 let store len src value state th=INST[len,`len:num`;src,`data:int64`;value,`value:num`;state,h](SPEC_ALL th) in
 let ad=store `alen:num` `ad:int64` `aad:num` h CANDIDATE_AEAD_DECRYPT_AAD_PADDED_INPUT in
 let acc th=let _,e=dest_imp(concl th) in let _,xs=strip_comb e in
   let _,out=dest_abs(el 2 xs) in rhs(last(conjuncts out)) in
 let ct=store `clen:num` `ct:int64` `cipher:num` (acc ad) CANDIDATE_AEAD_DECRYPT_TEXT_PADDED_INPUT in
 let data=`read (memory :> bytes(ct,clen)) (s:armstate)=cipher`
 and areg=`read X23 (s:armstate)=word alen` and lenreg=`read X20 (s:armstate)=word clen`
 and creg=`read X21 (s:armstate)=ct` in
 let imgs=filter aead_auth_image (aead_auth_region_all_fields ct) in
 let adplus=aead_auth_carry aead_auth_update_areas ad (imgs@[areg;lenreg;creg;data]) [`X23`;`X20`;`X21`] imgs [`ct:int64`,`clen:num`] [] [] in
 let packed t=striplist dest_pair(rhs(concl(aead_encrypt_expand t))) in
 let final=SPECL([`pc:num`;`sp:int64`;`obj:int64`;wordlen;wordtext] @ packed key @ packed(acc ct)) CANDIDATE_AEAD_DECRYPT_LENGTH_UPDATE in
 let final=PURE_REWRITE_RULE[GSYM(aead_encrypt_expand key);GSYM(aead_encrypt_expand(acc ct))] final in
 let imgs=filter aead_auth_image(aead_auth_region_all_fields final) in
 let ctplus=aead_auth_carry aead_auth_update_areas ct (imgs@[areg;lenreg]) [`X23`;`X20`] imgs [] [] [] in
 let auth=aead_auth_region_chain ctplus final in
 GEN_ALL(aead_auth_region_chain adplus auth);;

let aead_poly_decrypt_auth_layout = new_definition
 `aead_poly_decrypt_auth_layout pc sp obj ad alen ct clen <=>
   aligned 16 sp /\ nonoverlapping (sp,16) (obj:int64,56) /\
   ALLPAIRS nonoverlapping [(sp,16);(word_add obj (word 36),20)]
     [(word pc,964);(word(pc+2464),292);(word(pc+2812),8);
      (word(pc+298224),128);(word(pc+297824),188);(ad,alen);(ct,clen)]`;;

let CANDIDATE_AEAD_DECRYPT_AUTH_INPUT =
 let raw=REWRITE_RULE[AEAD_POLY_AUTH_WORDS](SPEC_ALL CANDIDATE_AEAD_DECRYPT_PADDED_REGIONS) in
 let old,run=dest_imp(concl raw) in let op,args=strip_comb run in
 let s,p=dest_abs(el 1 args) in
 let rec parts t=if is_conj t then parts(lhand t) @ parts(rand t) else [t] in
 let rec unique l=match l with []->[] | x::xs-> x::unique (filter(fun t->not(aconv t x))xs) in
 let pre=mk_abs(s,list_mk_conj(unique(parts p))) in
 let guard=`alen<2 EXP 63 /\ clen<2 EXP 38 /\ aead_poly_decrypt_auth_layout pc sp obj ad alen ct clen` in
 let partition len=let th=CONJUNCT1(REWRITE_RULE[ARITH](SPECL[len;`16`] DIVISION)) in
    SYM(CONV_RULE(RAND_CONV(LAND_CONV(REWR_CONV MULT_SYM)))th) in
 let ranges w n src len =
  let k=mk_binop `(*):num->num->num` `16` (mk_binop `(DIV)` len `16`) and m=mk_binop `(MOD)` len `16` in
  map (fun t->REWRITE_RULE[partition len](SPECL [w;n;src;k;m]t)) [AEAD_POLY_PREFIX_DISJOINT;AEAD_POLY_TAIL_DISJOINT] in
 let stored=`word_add obj (word 36):int64` in
 let slices=flat(map (fun (w,n)->ranges w n `ad:int64` `alen:num` @ ranges w n `ct:int64` `clen:num`)
           [`sp:int64`,`16`;stored,`20`]) in
 let geometry=prove(mk_imp(guard,old),
   REWRITE_TAC[aead_poly_decrypt_auth_layout;ALLPAIRS;ALL] THEN STRIP_TAC THEN
   MAP_EVERY (fun th->MP_TAC th THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) slices THEN
   ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC) in
 let claim=list_mk_comb(op,[hd args;pre;el 2 args;el 3 args]) in
 let strengthen=prove(mk_imp(run,claim),MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN
   REWRITE_TAC[SUBSUMED_REFL] THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
 GEN_ALL(DISCH guard(MP strengthen(MP raw(MP geometry(ASSUME guard)))));;
let CANDIDATE_AEAD_DECRYPT_AUTH_INPUT_MOD=aead_poly_section_residue CANDIDATE_AEAD_DECRYPT_AUTH_INPUT;;

let aead_auth_compact_frame machine =
 let th=SPEC_ALL machine in let g,e=dest_imp(concl th) in let op,args=strip_comb e in
 let old=el 3 args and frame=`MAYCHANGE[X18;X24;X25;X26;X27;X28;X30] ,,
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE[memory :> bytes(sp:int64,16);memory :> bytes(word_add (obj:int64) (word 36),20)]` in
 let sub=prove(mk_binop `(subsumed):(armstate->armstate->bool)->(armstate->armstate->bool)->bool` old frame,
   REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC) in
 GEN_ALL(DISCH g (MATCH_MP ENSURES_FRAME_SUBSUMED
   (CONJ sub (MP th(ASSUME g)))));;
