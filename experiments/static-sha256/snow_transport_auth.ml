(* The comparison returns its stack pointer. Carry it and the context pointer past the final tag branch. *)
let CANDIDATE_SNOW_TRANSPORT_AUTH_BRANCH =
 let word_route = (let th=SPEC_ALL CANDIDATE_AEAD_DECRYPT_AUTH_TAG_WORD in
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
 let retained = aead_auth_carry `[]:(int64#num)list` (DISCH `T` route)
      [`read SP(s:armstate)=sp`;`read X19(s:armstate)=obj`] [`SP`;`X19`] [] [] [] [] in
 let endgate=aead_auth_region_chain compared retained in
 GEN_ALL(aead_auth_region_chain first endgate)) in
 let valued = (let th=SPEC_ALL word_route in
 let g,e=dest_imp(concl th) in let op,xs=strip_comb e in let s,post=dest_abs(el 2 xs) in
 let rule=SPEC_ALL AEAD_RFC8439_AUTH_ACCEPT in let bounds,decision=dest_imp(concl rule) in
 let guard=mk_conj(g,bounds) in let a,b=CONJ_PAIR(ASSUME guard) in
 let eq=MP rule b in let revised=mk_abs(s,subst[rhs decision,lhs decision]post) in
 GEN_ALL(DISCH guard (TAC_PROOF((["word",MP th a;"rfc",eq],list_mk_comb(op,[hd xs;el 1 xs;revised;el 3 xs])),
     MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 xs) THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[];FIRST_ASSUM ACCEPT_TAC])))) in
 aead_auth_from_key(aead_auth_public_layout valued `[(tag:int64,16)]`);;


(* Reassemble the caller-visible ABI and the live streaming state alongside
   the numerical tag decision. The MAC writes its own stack and accumulator. *)
let SNOW_OPEN_BYTES64 = prove
 (`!p s. read (memory :> bytes(p,8)) (s:armstate) = val(read(memory :> bytes64 p)s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE;BYTES64_WBYTES;VAL_READ_WBYTES;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CANDIDATE_SNOW_TRANSPORT_AUTH_FRAMED =
 let frame = `[(word_sub sp (word 80):int64,80);(sp:int64,80);(sp,16);
    (word_add (obj:int64) (word 36),20);(word_add(word_sub sp (word 16))(word 12),1)]` in
 let at i=vsubst[mk_small_numeral i,`i:num`] `word_add (sp:int64)(word i)` in
 let areas=[`ct:int64`,`clen:num`,`cipher:num`; `word_add (obj:int64)(word 56)`,`129`,`stream:num`;
            at 88,`8`,`val(lr:int64)`; at 160,`8`,`val(saved20:int64)`;at 168,`8`,`val(saved19:int64)`] in
 let fields=map(fun (ptr,len,value)->vsubst[ptr,`p:int64`;len,`k:num`;value,`v:num`]
              `read(memory :> bytes(p:int64,k:num))(s:armstate)=v`) areas in
 GEN_ALL(REWRITE_RULE[SNOW_OPEN_BYTES64;VAL_EQ]
   (aead_auth_carry frame (SPEC_ALL CANDIDATE_SNOW_TRANSPORT_AUTH_BRANCH) fields [] []
       (map(fun (a,n,_) -> a,n) areas) [] []));;

let CANDIDATE_SNOW_TRANSPORT_AUTH_ENTRY = prove
 (`!pc sp obj ad alen ct clen tag lr saved19 saved20.
   aligned 16 sp /\ clen<=0x3fffffffbf /\ nonoverlapping(sp,176)(word pc,964)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s=word pc /\
         read SP s=word_add sp (word 176) /\ read X30 s=lr /\ read X19 s=saved19 /\ read X20 s=saved20 /\
         C_ARGUMENTS [obj;ad;word alen;ct;word clen;tag] s)
    (\s. aligned_bytes_loaded s (word pc) aead_detached_decrypt_mc /\ read PC s=word(pc+160) /\
         read SP s=sp /\ read X19 s=obj /\ read X20 s=word clen /\ read X21 s=ct /\
         read X22 s=tag /\ read X23 s=word alen /\ read X24 s=ad /\ read X2 s=word alen /\
         read X29 s=word_add sp (word 80) /\ read(memory :> bytes64(word_add sp (word 88))) s=lr /\
         read(memory :> bytes64(word_add sp (word 160))) s=saved20 /\ read(memory :> bytes64(word_add sp (word 168))) s=saved19)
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


(* Disjointness of the ABI spill area from the live inputs is required at
   entry. The saved register values at +88, +160 and +168 are produced by
   that entry's stores, so callers need only supply registers, not spills. *)
let CANDIDATE_SNOW_TRANSPORT_AUTHENTICATE =
 let incoming=SPEC_ALL CANDIDATE_SNOW_TRANSPORT_AUTH_ENTRY
 and route=SPEC_ALL CANDIDATE_SNOW_TRANSPORT_AUTH_FRAMED in
 let fields=aead_auth_region_all_fields route in
 let spill t=exists (fun x -> vfree_in x t) [`lr:int64`;`saved19:int64`;`saved20:int64`] in
 let memory t=if aead_auth_image t then true else if not(is_eq t) then false else
   let f,args=strip_comb(lhs t) in if not(is_const f) then false else
   let n=fst(dest_const f) in n="aead_poly_limbs" || n="aead_poly_pad" || (n="read" && is_comb(hd args)) in
 let keep=filter (fun t->memory t && not(spill t)) fields and images=filter aead_auth_image fields in
 let limb i=if i=0 then `obj:int64` else vsubst[mk_small_numeral i,`i:num`] `word_add (obj:int64)(word i)` in
 let preserved=aead_auth_carry `[(sp:int64,176)]` incoming keep [] images
      [`ad:int64`,`alen:num`;`ct:int64`,`clen:num`;`word_add (obj:int64)(word 56)`,`129`]
      (map limb [0;4;8;12;16;20;24;28;32;36;40;44;48;52]) [`tag:int64`] in
 GEN_ALL(aead_auth_region_chain preserved route);;
(* The guard is inhabited at both ends of the nonempty transport range.
   The object lies 132 bytes above the outer SP and the tag follows the wire payload. *)
let SNOW_TRANSPORT_SERVICE_GEOMETRY =
 let th=SPEC_ALL CANDIDATE_SNOW_TRANSPORT_AUTHENTICATE in
 let sub=[`0xb446c0`,`pc:num`;`word 0x4000000:int64`,`sp:int64`;
          `word(0x4000000+176+132):int64`,`obj:int64`;`word 1:int64`,`ad:int64`;`0`,`alen:num`;
          `word 0x5000000:int64`,`ct:int64`;`word_add (word 0x6000000) (word clen):int64`,`tag:int64`] in
 let guard=fst(dest_imp(concl(INST sub th))) in
 let sample n=vsubst[mk_small_numeral n,`clen:num`] guard in
 prove(mk_conj(sample 1,sample 65519),
   REWRITE_TAC[aead_poly_decrypt_tag_layout;ALLPAIRS;ALL;APPEND;aligned;NONOVERLAPPING_QFREE;DIMINDEX_64] THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
   CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
