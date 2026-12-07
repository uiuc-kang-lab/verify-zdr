(* At the public adapter's return, the writer hashes the previous 32-byte
   transcript followed by its own 32-byte public key, then enters DH with
   the original private-key and peer pointers. *)
let CANDIDATE_NOISE_WRITER_PUBLIC_HASH_TO_DH =
  let sp = `word_add ms (word 528):int64` and pc = `0xb06eb8` in
  let first = SPECL [sp;`adapter:int64`;`state:int64`] CANDIDATE_NOISE_WRITER_MIX_PUBLIC_CALL in
  let hash = INST [`adapter:int64`,`receiver:int64`;`shaobj:int64`,`obj:int64`;
    `word_add state (word 32):int64`,`left:int64`;sp,`right:int64`;`word_add ms (word 560):int64`,`out:int64`;
    `pub:int256`,`peer:int256`;`word(0xb06eb8+92):int64`,`lr:int64`] (SPEC_ALL CANDIDATE_HASH_32_32_WORDS) in
  let dh = REWRITE_RULE[] (SPECL [pc;sp;`adapter:int64`;`private:int64`;`peer:int64`] CANDIDATE_WRITER_DH_CALL) in
  let guard,body = dest_imp(concl hash) and h,a=strip_comb(concl first) in
  let _,b=strip_comb(concl dh) in
  let s,p=dest_abs(el 1 a) in
  let before = mk_abs(s,mk_conj(p,`candidate_hmac_value_domain adapter shaobj s /\
       read X20 s=dst /\ read X22 s=peer /\ read X23 s=private /\ read X29 s=word_add ms (word 832) /\
       read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state (word 32))) s=prior /\
       read(memory :> bytes256(word_add ms (word 528))) s=pub /\
       read(memory :> bytes64(word_add ms (word 840))) s=lr`)) in
  let after = mk_abs(s,mk_conj(snd(dest_abs(el 2 b)),`read SP s=word_add ms (word 528) /\
       read X19 s=state /\ read X20 s=dst /\ read X21 s=adapter /\ read X22 s=peer /\ read X23 s=private /\
       read X29 s=word_add ms (word 832) /\ read(memory :> bytes64(word_add ms (word 840))) s=lr /\
       read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state (word 32))) s=prior /\
       read(memory :> bytes256(word_add ms (word 528))) s=pub /\
       read(memory :> bytes256(word_add ms (word 560))) s=noise_handshake_public_hash prior pub`)) in
  let layout = `ALLPAIRS nonoverlapping [(ms:int64,928);(shaobj,105)] [(word 0xb06eb8,1364);(state,64)] /\
                nonoverlapping (ms,928) (shaobj,105)` in
  let frame=el 3(snd(strip_comb body)) in
  let goal=mk_imp(mk_conj(guard,layout),list_mk_comb(h,[hd a;before;after;frame])) in
  let code = fst NOISE_WRITER_PUBLIC_ENTRY_EXEC in
  let lengths=map fst [CANDIDATE_HASH_EXEC;SHA256_RESET_EXEC;SHA_INPUT_PREFIX_EXEC;SHA_RESULT_EXEC;
                      CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;CANDIDATE_COMPRESS_EXEC] in
  let rules=[code;HASH_SHORT_STATIC_CODE;SHA_STREAM_CODE_IMAGE;C_ARGUMENTS;ALL;ALLPAIRS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
    MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] @ lengths in
  let invoke label th = let th=CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th) in
    MP_TAC th THEN (if is_imp(concl th) then ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] else ALL_TAC) THEN
    ARM_BIGSTEP_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC label THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SHA_STREAM_CODE_IMAGE;code];ALL_TAC] THEN invoke "s1" first THEN invoke "s2" hash THEN invoke "s3" dh THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
