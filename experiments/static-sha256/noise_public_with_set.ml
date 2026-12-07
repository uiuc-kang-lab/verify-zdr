(* The two setter obligations use the same scratch span below the public
   adapter. Only the output of the first invocation goes on the wire. *)
let noise_public_set_call =
  `ensures arm
    (\s. D s /\ read PC s=word 0xb41bd0 /\ read SP s=sp /\ read X30 s=ret /\
         C_ARGUMENTS [obj;src;word 32] s /\ read(memory :> bytes256 src) s=scalar)
    (\s. read PC s=ret /\ read SP s=sp /\ read(memory :> bytes256 obj) s=scalar /\
         read(memory :> bytes256(word_add obj (word 32))) s=point)
    (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(scratch,depth);memory :> bytes(obj,64)])`;;

let CANDIDATE_PUBLIC_ADAPTER_FROM_SET =
  let base=`0xb0ed6c` in
  let incoming=[base;`sp:int64`;`adapter:int64`;`obj:int64`;`private:int64`;`out:int64`;`raw:int256`;
                `fp:int64`;`lr:int64`;`r19:int64`;`r20:int64`;`r21:int64`;`r22:int64`] in
  let enter=SPECL incoming CANDIDATE_PUBLIC_INSTALL in
  let get=SPECL [`sp:int64`;`obj:int64`;`pub:int256`] CANDIDATE_PUBLIC_GET_AND_RETIRE in
  let finish=SPECL [base;`sp:int64`;`out:int64`;`pub:int256`;`fp:int64`;`lr:int64`;
                         `r19:int64`;`r20:int64`;`r21:int64`;`r22:int64`] CANDIDATE_PUBLIC_RETURN in
  let setter src scalar point ret=vsubst[src,`src:int64`;scalar,`scalar:int256`;point,`point:int256`;
      ret,`ret:int64`] noise_public_set_call in
  let first=setter `sp:int64` `dalek_clamped_scalar raw` `pub:int256` `word(0xb0ed6c+92):int64`
  and second=setter `word 0x202d38:int64` `word 0:int256` `retired:int256` `word(0xb0ed6c+140):int64` in
  let frame=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(scratch,depth);memory :> bytes(sp,112);memory :> bytes(obj,64);memory :> bytes(out,32)]` in
  let stable=vsubst[frame,`bigframe:armstate->armstate->bool`] `!s:armstate. !t:armstate. D s /\ bigframe s t ==> D t` in
  let geometry=`aligned 16 (sp:int64) /\ nonoverlapping (sp,112) (scratch,depth) /\ nonoverlapping (sp,112) (obj,64) /\
    nonoverlapping (sp,112) (out,32) /\ nonoverlapping (obj,64) (out,32) /\
    ALLPAIRS nonoverlapping [(scratch,depth);(sp,112);(obj,64);(out,32)]
      [(word 0xb0ed6c,312);(word 0xb41ce0,12);(word 0xbae418,8);(word 0xbae428,8);(word 0x202d38,32);
       (adapter,32);(private,32)]` in
  let _,e=dest_imp(concl enter) and _,f=dest_imp(concl finish) in
  let h,a=strip_comb e and _,b=strip_comb f in
  let s,p=dest_abs(el 1 a) and _,q=dest_abs(el 2 b) in
  let before=mk_abs(s,mk_conj(p,`D (s:armstate) /\ aligned_bytes_loaded s (word 0xb41ce0) candidate_snow_pubkey_mc /\
     read(memory :> bytes64(word 0xbae428)) s=word 0xb41ce0 /\ read(memory :> bytes256(word 0x202d38)) s=word 0`)) in
  let after=mk_abs(s,mk_conj(q,`D (s:armstate) /\ read(memory :> bytes256 obj) s=word 0 /\
                        read(memory :> bytes256(word_add obj (word 32))) s=retired`)) in
  let goal=mk_imp(list_mk_conj[stable;first;second;geometry],list_mk_comb(h,[hd a;before;after;frame])) in
  let images=[AEAD_FINAL_CODE_IMAGE `candidate_public_adapter_mc:byte list` CANDIDATE_PUBLIC_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `candidate_snow_pubkey_mc:byte list` CANDIDATE_SNOW_PUBKEY_EXEC] in
  let rules=images @ [C_ARGUMENTS;ALL;ALLPAIRS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
    MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let f=rhs(concl(REWRITE_CONV rules frame)) in
  let stage label th = MP_TAC(norm th) THEN
    (if is_imp(concl th) then ANTS_TAC THENL[ASM_REWRITE_TAC[];ALL_TAC] else ALL_TAC) THEN
    DISCH_THEN(fun leaf->
      let below=prove(list_mk_icomb "subsumed" [rand(concl leaf);f],SUBSUMED_MAYCHANGE_TAC) in
      W(fun (asl,_)->
        let st=snd(find(fun (_,th)->aconv(concl th)(concl(norm(ASSUME stable)))) asl) in
        let carried=BETA_RULE(MATCH_MP CANDIDATE_DOMAIN_FRAME_RULE (CONJ st (CONJ below leaf))) in
        MP_TAC carried THEN ARM_BIGSTEP_TAC CANDIDATE_PUBLIC_ADAPTER_EXEC label THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC))) in
  let stage_assumption label premise = W(fun (asl,_)->stage label
    (snd(find(fun (_,th)->aconv(concl th)(concl(norm(ASSUME premise)))) asl))) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb0ed6c) candidate_public_adapter_mc` ASSUME_TAC THENL
      [ASM_REWRITE_TAC images;ALL_TAC] THEN
    stage "s1" enter THEN stage_assumption "s2" first THEN stage "s3" get THEN stage_assumption "s4" second THEN
    stage "s5" finish THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
