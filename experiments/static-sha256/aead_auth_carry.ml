(* Carry the input bytes, code images, or callee-saved registers required by
   the next native stage. Give each memory observation its actual width. *)
let aead_auth_images =
 let image mc exec n = mc,(AEAD_FINAL_CODE_IMAGE mc exec,mk_small_numeral n) in
 [image `aead_detached_decrypt_mc:byte list` AEAD_DETACHED_DECRYPT_EXEC 964;
  image `candidate_poly_block_mc:byte list` CANDIDATE_POLY_BLOCK_EXEC 292;
  image `poly_proc_mc:byte list` POLY_PROC_EXEC 8;
  image `candidate_memset_mc:byte list` CANDIDATE_MEMSET_EXEC 128;
  image `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC 188;
  image `aead_poly_finalize_mc:byte list` AEAD_POLY_FINALIZE_EXEC 56;
  image `candidate_poly_final_mc:byte list` CANDIDATE_POLY_FINAL_EXEC 292;
  image `aead_black_box_mc:byte list` AEAD_BLACK_BOX_EXEC 20];;

let aead_auth_carry areas machine fields regs images bytes words32 words128 =
 let g,e=dest_imp(concl machine) in let _,args=strip_comb e in
 let frame=el 3 args and state=`s:armstate` in
 let image t=let _,xs=strip_comb t in let addr=el 1 xs and mc=el 2 xs in
   let rule,n=assoc mc aead_auth_images in (addr,n),rule in
 let loaded=map image images in
 let bytes=map fst loaded @ bytes in
 let targets=bytes @ map(fun addr->addr,`4`) words32 @ map(fun addr->addr,`16`) words128 in
 let layout=dalek_region_layout areas (mk_list(map mk_pair targets,`:int64#num`)) in
 let keep=mk_abs(state,list_mk_conj fields) in
 let inv=ISPECL(args@[keep]) ENSURES_FRAME_INVARIANT in
 let goal=fst(dest_conj(fst(dest_imp(concl inv)))) in
 let reg c=let rd s=list_mk_icomb "read" [c;s] in
   prove(mk_imp(list_mk_comb(frame,[`s:armstate`;`t:armstate`]),mk_eq(rd `t:armstate`,rd `s:armstate`)),
     REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS;MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN
     PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
     REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN READ_OVER_WRITE_ORTHOGONAL_TAC) in
 let memory width component substitutions =
   if substitutions=[] then [] else
   let proof=dalek_framed_read frame [SOME_FLAGS] areas component width in
   map(fun inst->INST inst proof) substitutions in
 let byte_reads=memory `k:num` `memory :> bytes(p:int64,k:num)`
      (map(fun (p,k)->[p,`p:int64`;k,`k:num`])bytes) in
 let addresses=map (fun p->[p,`p:int64`]) in
 let word_reads=memory `4` `memory :> bytes32(p:int64)` (addresses words32) @
                memory `16` `memory :> bytes128(p:int64)` (addresses words128) in
 let stable=TAC_PROOF((["layout",ASSUME layout],goal),
   BETA_TAC THEN REWRITE_TAC(aead_poly_pad::aead_poly_limbs::map snd loaded) THEN
   CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN MAP_EVERY X_GEN_TAC [`s:armstate`;`t:armstate`] THEN
   STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[ALLPAIRS;ALL]) THEN
   REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
   MAP_EVERY (fun th->MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS;ALL];DISCH_TAC])
     (map reg regs @ byte_reads @ word_reads) THEN ASM_REWRITE_TAC[]) in
 let guard=mk_conj(g,layout) in let base,spaces=CONJ_PAIR(ASSUME guard) in
 DISCH guard(BETA_RULE(MATCH_MP inv (CONJ (PROVE_HYP spaces stable) (MP machine base))));;

let aead_auth_region_chain left right =
 let ga,ea=dest_imp(concl left) and gb,eb=dest_imp(concl right) in
 let op,aa=strip_comb ea and _,ba=strip_comb eb in
 let guard=mk_conj(ga,gb) in let a,b=CONJ_PAIR(ASSUME guard) in
 let post=el 2 aa in
 let next=prove(mk_imp(concl(MP right b),list_mk_comb(op,[hd ba;post;el 2 ba;el 3 ba])),
   MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN REWRITE_TAC[SUBSUMED_REFL] THEN
   CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
 DISCH guard(MATCH_MP ENSURES_TRANS (CONJ (MP left a) (MP next (MP right b))));;

let aead_auth_region_pre th =
  let _,e=dest_imp(concl th) in let _,a=strip_comb e in let _,p=dest_abs(el 1 a) in conjuncts p;;
let aead_auth_region_all_fields th =
 let rec flatten t=if is_conj t then flatten(lhand t) @ flatten(rand t) else [t] in
 flat(map flatten (aead_auth_region_pre th));;
let aead_auth_image t = let f,_=strip_comb t in is_const f && fst(dest_const f)="aligned_bytes_loaded";;


let aead_auth_update_areas = `[(sp:int64,16);(word_add obj (word 36):int64,20)]`;;
