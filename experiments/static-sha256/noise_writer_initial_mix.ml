(* The upper writer first computes its public key, mixes it into the
   transcript, and dispatches the private/peer pointers to DH. The two
   Snow set calls are explicit to expose the fixed-base arithmetic boundary. *)
let CANDIDATE_NOISE_WRITER_ENTRY_TO_DH_FROM_SET =
  let local=`word_add ms (word 4992):int64` and sp=`word_add ms (word 5104):int64` in
  let first=SPECL [sp;`adapter:int64`;`state:int64`;`private:int64`;`peer:int64`;`dst:int64`;`lr:int64`]
    CANDIDATE_NOISE_WRITER_PUBLIC_ENTRY in
  let public=INST [local,`sp:int64`;`ms:int64`,`scratch:int64`;`4992`,`depth:num`;sp,`out:int64`;
    `word_add ms (word 5408):int64`,`fp:int64`;`word(0xb06eb8+64):int64`,`lr:int64`;
    `state:int64`,`r19:int64`;`dst:int64`,`r20:int64`;`adapter:int64`,`r21:int64`;`peer:int64`,`r22:int64`]
    (SPEC_ALL CANDIDATE_PUBLIC_ADAPTER_FROM_SET) in
  let mix=INST [`word_add ms (word 4576):int64`,`ms:int64`] (SPEC_ALL CANDIDATE_NOISE_WRITER_PUBLIC_HASH_TO_DH) in
  let g1,e=dest_imp(concl first) and g2,_=dest_imp(concl public) and g3,f=dest_imp(concl mix) in
  let h,a=strip_comb e and _,b=strip_comb f and _,p=strip_comb(snd(dest_imp(concl public))) in
  let s,incoming=dest_abs(el 1 a) in
  let pre=mk_abs(s,mk_conj(incoming,`D (s:armstate) /\ candidate_hmac_value_domain adapter shaobj s /\
    aligned_bytes_loaded s (word 0xb0ed6c) candidate_public_adapter_mc /\
    aligned_bytes_loaded s (word 0xb41ce0) candidate_snow_pubkey_mc /\
    read(memory :> bytes64(word_add adapter (word 16))) s=obj /\
    read(memory :> bytes64(word_add adapter (word 24))) s=word 0xbae3e8 /\
    read(memory :> bytes64(word 0xbae418)) s=word 0xb41bd0 /\ read(memory :> bytes64(word 0xbae428)) s=word 0xb41ce0 /\
    read(memory :> bytes256(word 0x202d38)) s=word 0 /\ read(memory :> bytes256 private) s=raw /\
    read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state (word 32))) s=prior`)) in
  let caller_stable=vsubst[el 3 a,`writes:armstate->armstate->bool`] `!s:armstate. !t:armstate. D s /\ writes s t ==> D t` in
  let layout=`ALLPAIRS nonoverlapping [(ms:int64,5504);(obj,64);(shaobj,105)]
    [(word 0xb06eb8,1364);(word 0xb0ed6c,312);(word 0xb41ce0,12);(word 0xbae418,8);(word 0xbae428,8);
     (word 0x202d38,32);(adapter,40);(private,32);(state,64);
     (word 0xb0ec5c,272);(word 0xb4282c,36);(word 0xb42750,220);(word 0xb42850,492);(word 0xb8d220,188);
     (word 0xb8d3b0,128);(word 0xb4787c,7880);(word 0x200600,16);(word 0x202d18,16);(word 0x202d28,16)] /\
     nonoverlapping (ms,5504) (obj,64) /\ nonoverlapping (ms,5504) (shaobj,105) /\ nonoverlapping (obj,64) (shaobj,105)` in
  let frame=list_mk_icomb ",," [el 3 a;list_mk_icomb ",," [el 3 p;el 3 b]] in
  let goal=mk_imp(list_mk_conj[g1;g2;g3;caller_stable;layout],list_mk_comb(h,[hd a;pre;el 2 b;frame])) in
  let images=[AEAD_FINAL_CODE_IMAGE `candidate_public_adapter_mc:byte list` CANDIDATE_PUBLIC_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `candidate_snow_pubkey_mc:byte list` CANDIDATE_SNOW_PUBKEY_EXEC;
              AEAD_FINAL_CODE_IMAGE `cipher_write_handshake_mc:byte list` NOISE_WRITER_PUBLIC_ENTRY_EXEC] in
  let lengths=map fst [CANDIDATE_HASH_EXEC;SHA256_RESET_EXEC;SHA_INPUT_PREFIX_EXEC;SHA_RESULT_EXEC;
                  CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;CANDIDATE_COMPRESS_EXEC] in
  let rules=images @ lengths @ [HASH_SHORT_STATIC_CODE;SHA_STREAM_CODE_IMAGE;C_ARGUMENTS;ALL;ALLPAIRS;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;
    SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let lift leaf= W(fun (asl,_)->
    let stable=snd(find(fun (_,a)->aconv(concl a)(concl(norm(ASSUME caller_stable)))) asl) in
    MP_TAC(BETA_RULE(MATCH_MP CANDIDATE_DOMAIN_FRAME_RULE (CONJ stable (CONJ (ISPEC(rand(concl leaf)) SUBSUMED_REFL) leaf))))) in
  let invoke st carry th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    (if carry then DISCH_THEN lift else ALL_TAC) THEN ARM_BIGSTEP_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC st THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images;ALL_TAC] THEN invoke "s1" true first THEN invoke "s2" false public THEN invoke "s3" false mix THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
