(* The two setter obligations use the same scratch span below the public
   adapter. Only the output of the first invocation goes on the wire. *)
let client_noise_public_set_call =
  `ensures arm
    (\s. D s /\ read PC s=word 0x514258 /\ read SP s=sp /\ read X30 s=ret /\
         C_ARGUMENTS [obj;src;word 32] s /\ read(memory :> bytes256 src) s=scalar)
    (\s. read PC s=ret /\ read SP s=sp /\ read(memory :> bytes256 obj) s=scalar /\
         read(memory :> bytes256(word_add obj (word 32))) s=point)
    (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(scratch,depth);memory :> bytes(obj,64)])`;;

let CLIENT_PUBLIC_ADAPTER_FROM_SET =
  let base=`0x5139b8` in
  let incoming=[base;`sp:int64`;`adapter:int64`;`obj:int64`;`private:int64`;`out:int64`;`raw:int256`;
                `fp:int64`;`lr:int64`;`r19:int64`;`r20:int64`;`r21:int64`;`r22:int64`] in
  let enter=SPECL incoming CLIENT_PUBLIC_INSTALL in
  let get_call=SPECL [base;`obj:int64`] CLIENT_PUBLIC_GETTER_CALL in
  let get=SPECL [`0x514368`;`obj:int64`;`word(0x5139b8+104):int64`] CLIENT_SNOW_PUBKEY in
  let commit=SPECL [base;`sp:int64`;`obj:int64`;`out:int64`;`pub:int256`] CLIENT_PUBLIC_COMMIT_RESET in
  let finish=SPECL [base;`sp:int64`;`fp:int64`;`lr:int64`;
                         `r19:int64`;`r20:int64`;`r21:int64`;`r22:int64`] CLIENT_PUBLIC_RETURN_SAVED in
  let setter src scalar point ret=vsubst[src,`src:int64`;scalar,`scalar:int256`;point,`point:int256`;
      ret,`ret:int64`] client_noise_public_set_call in
  let first=setter `sp:int64` `dalek_clamped_scalar raw` `pub:int256` `word(0x5139b8+92):int64`
  and second=setter `word 0x22e340:int64` `word 0:int256` `retired:int256` `word(0x5139b8+140):int64` in
  let frame=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(scratch,depth);memory :> bytes(sp,80);memory :> bytes(obj,64);memory :> bytes(out,32)]` in
  let stable=vsubst[frame,`bigframe:armstate->armstate->bool`] `!s:armstate. !t:armstate. D s /\ bigframe s t ==> D t` in
  let geometry=`aligned 16 (sp:int64) /\ nonoverlapping (sp,80) (scratch,depth) /\ nonoverlapping (sp,80) (obj,64) /\
    nonoverlapping (sp,80) (out,32) /\ nonoverlapping (obj,64) (out,32) /\ nonoverlapping (scratch,depth) (out,32) /\
    ALLPAIRS nonoverlapping [(scratch,depth);(sp,80);(obj,64);(out,32)]
      [(word 0x5139b8,304);(word 0x514368,12);(word 0x5f0c50,8);(word 0x5f0c60,8);(word 0x22e340,32);
       (adapter,32);(private,32)]` in
  let _,e=dest_imp(concl enter) and _,f=dest_imp(concl finish) in
  let h,a=strip_comb e and _,b=strip_comb f in
  let s,p=dest_abs(el 1 a) and _,q=dest_abs(el 2 b) in
  let before=mk_abs(s,mk_conj(p,`D (s:armstate) /\ aligned_bytes_loaded s (word 0x514368) client_snow_pubkey_mc /\
     read(memory :> bytes64(word 0x5f0c60)) s=word 0x514368 /\ read(memory :> bytes256(word 0x22e340)) s=word 0`)) in
  let after=mk_abs(s,mk_conj(q,`D (s:armstate) /\ read(memory :> bytes256 out) s=pub /\ read(memory :> bytes256 obj) s=word 0 /\
                        read(memory :> bytes256(word_add obj (word 32))) s=retired`)) in
  let goal=mk_imp(list_mk_conj[stable;first;second;geometry],list_mk_comb(h,[hd a;before;after;frame])) in
  let images=[AEAD_FINAL_CODE_IMAGE `client_public_adapter_mc:byte list` CLIENT_PUBLIC_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `client_snow_pubkey_mc:byte list` CLIENT_SNOW_PUBKEY_EXEC] in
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
        MP_TAC carried THEN ARM_BIGSTEP_TAC CLIENT_PUBLIC_ADAPTER_EXEC label THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC))) in
  let stage_assumption label premise = W(fun (asl,_)->stage label
    (snd(find(fun (_,th)->aconv(concl th)(concl(norm(ASSUME premise)))) asl))) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x5139b8) client_public_adapter_mc` ASSUME_TAC THENL
      [ASM_REWRITE_TAC images;ALL_TAC] THEN
    stage "s1" enter THEN stage_assumption "s2" first THEN stage "s3" get_call THEN stage "s4" get THEN stage "s5" commit THEN stage_assumption "s6" second THEN
    stage "s7" finish THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

(* The actual fixed-base call may use up to 4,864 bytes below the Snow
   frame. It may overwrite its input copy as well as its public output.
   Its Edwards scalar-multiplication value appears as an explicit premise. *)
let client_noise_public_fixed_base_call =
 `ensures arm
   (\s. D s /\ read PC s=word 0x517edc /\ read SP s=word_add ms (word 4864) /\
        read X0 s=word_add ms (word 4896) /\ read X8 s=word_add ms (word 4928) /\
        read X30 s=word(0x514258+208) /\ read(memory :> bytes256(word_add ms (word 4896))) s=scalar)
   (\s. read PC s=word(0x514258+208) /\ read SP s=word_add ms (word 4864) /\
        read(memory :> bytes256(word_add ms (word 4928))) s=point)
   (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(ms,4864);memory :> bytes(word_add ms (word 4896),64)])`;;

let CLIENT_SNOW_SET_FROM_FIXED_BASE =
  let entrysp=`word_add ms (word 4992):int64` and local=`word_add ms (word 4864):int64` in
  let enter=SPECL [local;`obj:int64`;`src:int64`;`scalar:int256`;`fp:int64`;`ret:int64`;`r19:int64`]
    CLIENT_SNOW_SET_TO_FIXED_BASE in
  let leave=SPECL [`0x514258`;local;`obj:int64`;`point:int256`;`fp:int64`;`ret:int64`;`r19:int64`]
    CLIENT_SNOW_SET_RET in
  let out=vsubst[entrysp,`sp:int64`;`ms:int64`,`scratch:int64`;`4992`,`depth:num`] client_noise_public_set_call in
  let big=`MAYCHANGE [SP;X18;X19;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(ms,4992);memory :> bytes(obj,64)]` in
  let stable=vsubst[big,`bigframe:armstate->armstate->bool`]
     `!s:armstate. !t:armstate. D s /\ bigframe s t ==> D t` in
  let images=`!s:armstate. D s ==> aligned_bytes_loaded s (word 0x514258) client_snow_set_mc /\
                                 aligned_bytes_loaded s (word 0x56c2f0) candidate_memcpy_mc` in
  let layout=`aligned 16 (ms:int64) /\ nonoverlapping (ms,4992) (src,32) /\ nonoverlapping (ms,4992) (obj,64) /\
     ALLPAIRS nonoverlapping [(ms,4992);(obj,64)] [(word 0x514258,256);(word 0x56c2f0,188)]` in
  let rules=[C_ARGUMENTS;ALL;ALLPAIRS;NOISE_DH_LANES;SHA_STREAM_CODE_IMAGE;fst CLIENT_SNOW_SET_EXEC;fst CANDIDATE_MEMCPY_EXEC;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;
    SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) o REWRITE_RULE rules in
  let big=rhs(concl(REWRITE_CONV rules big)) in
  let geometry=REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let stage n th=MP_TAC(norm th) THEN (if is_imp(concl th) then ANTS_TAC THENL [geometry;ALL_TAC] else ALL_TAC) THEN
    DISCH_THEN(fun leaf->
      let below=prove(list_mk_icomb "subsumed" [rand(concl leaf);big],SUBSUMED_MAYCHANGE_TAC) in
      W(fun (asl,_)->let stab=snd(find(fun (_,a)->aconv(concl a)(concl(norm(ASSUME stable)))) asl) in
        MP_TAC(BETA_RULE(MATCH_MP CANDIDATE_DOMAIN_FRAME_RULE (CONJ stab (CONJ below leaf)))) THEN
        ARM_BIGSTEP_TAC CLIENT_SNOW_SET_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC))) in
  GEN_ALL(prove(mk_imp(list_mk_conj[stable;images;client_noise_public_fixed_base_call;layout],out),
    REWRITE_TAC rules THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_PRESERVED_TAC "fp" `X29` THEN ENSURES_PRESERVED_TAC "r19" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN
    W(fun (asl,_)->let bind=snd(find(fun (_,t)->aconv(concl t)(concl(norm(ASSUME images)))) asl) in
      let ds=snd(find(fun (_,t)->aconv(concl t)`(D:armstate->bool) s0`) asl) in
      MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP (SPEC `s0:armstate` bind) ds))) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x514258) client_snow_set_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC rules THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    stage "s1" enter THEN
    W(fun (asl,_)->stage "s2" (snd(find(fun (_,t)->aconv(concl t)(concl(norm(ASSUME client_noise_public_fixed_base_call)))) asl))) THEN
    stage "s3" leave THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
