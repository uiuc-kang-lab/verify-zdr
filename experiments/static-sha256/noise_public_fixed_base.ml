(* The actual fixed-base call may use up to 4,864 bytes below the Snow
   frame. It may overwrite its input copy as well as its public output.
   Its Edwards scalar-multiplication value appears as an explicit premise. *)
let noise_public_fixed_base_call =
 `ensures arm
   (\s. D s /\ read PC s=word 0xb4555c /\ read SP s=word_add ms (word 4864) /\
        read X0 s=word_add ms (word 4896) /\ read X8 s=word_add ms (word 4928) /\
        read X30 s=word(0xb41bd0+208) /\ read(memory :> bytes256(word_add ms (word 4896))) s=scalar)
   (\s. read PC s=word(0xb41bd0+208) /\ read SP s=word_add ms (word 4864) /\
        read(memory :> bytes256(word_add ms (word 4928))) s=point)
   (MAYCHANGE [X18;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(ms,4864);memory :> bytes(word_add ms (word 4896),64)])`;;

let CANDIDATE_SNOW_SET_FROM_FIXED_BASE =
  let entrysp=`word_add ms (word 4992):int64` and local=`word_add ms (word 4864):int64` in
  let enter=SPECL [local;`obj:int64`;`src:int64`;`scalar:int256`;`fp:int64`;`ret:int64`;`r19:int64`]
    CANDIDATE_SNOW_SET_TO_FIXED_BASE in
  let leave=SPECL [`0xb41bd0`;local;`obj:int64`;`point:int256`;`fp:int64`;`ret:int64`;`r19:int64`]
    CANDIDATE_SNOW_SET_RET in
  let out=vsubst[entrysp,`sp:int64`;`ms:int64`,`scratch:int64`;`4992`,`depth:num`] noise_public_set_call in
  let big=`MAYCHANGE [SP;X18;X19;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(ms,4992);memory :> bytes(obj,64)]` in
  let stable=vsubst[big,`bigframe:armstate->armstate->bool`]
     `!s:armstate. !t:armstate. D s /\ bigframe s t ==> D t` in
  let images=`!s:armstate. D s ==> aligned_bytes_loaded s (word 0xb41bd0) candidate_snow_set_mc /\
                                 aligned_bytes_loaded s (word 0xb8d220) candidate_memcpy_mc` in
  let layout=`aligned 16 (ms:int64) /\ nonoverlapping (ms,4992) (src,32) /\ nonoverlapping (ms,4992) (obj,64) /\
     ALLPAIRS nonoverlapping [(ms,4992);(obj,64)] [(word 0xb41bd0,256);(word 0xb8d220,188)]` in
  let rules=[C_ARGUMENTS;ALL;ALLPAIRS;NOISE_DH_LANES;SHA_STREAM_CODE_IMAGE;fst CANDIDATE_SNOW_SET_EXEC;fst CANDIDATE_MEMCPY_EXEC;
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
        ARM_BIGSTEP_TAC CANDIDATE_SNOW_SET_EXEC n THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC))) in
  GEN_ALL(prove(mk_imp(list_mk_conj[stable;images;noise_public_fixed_base_call;layout],out),
    REWRITE_TAC rules THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_PRESERVED_TAC "fp" `X29` THEN ENSURES_PRESERVED_TAC "r19" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN
    W(fun (asl,_)->let bind=snd(find(fun (_,t)->aconv(concl t)(concl(norm(ASSUME images)))) asl) in
      let ds=snd(find(fun (_,t)->aconv(concl t)`(D:armstate->bool) s0`) asl) in
      MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP (SPEC `s0:armstate` bind) ds))) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb41bd0) candidate_snow_set_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC rules THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    stage "s1" enter THEN
    W(fun (asl,_)->stage "s2" (snd(find(fun (_,t)->aconv(concl t)(concl(norm(ASSUME noise_public_fixed_base_call)))) asl))) THEN
    stage "s3" leave THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
