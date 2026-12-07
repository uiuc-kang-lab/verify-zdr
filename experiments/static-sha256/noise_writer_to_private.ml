(* Five instructions after the first transcript hash call dispatch to the
   private DH adapter. Verify its first nested transfer and the live writer
   return words using the payload that the caller actually saved. *)
let CANDIDATE_NOISE_WRITER_DH_TO_INSTALL =
  let outer=`word_add local (word 128):int64` in
  let first=REWRITE_RULE[] (SPECL [`0xb06eb8`;outer;`adapter:int64`;`private:int64`;`peer:int64`]
    CANDIDATE_WRITER_DH_CALL) in
  let last=INST [`0xb0ea80`,`pc:num`;`local:int64`,`sp:int64`;`word_add local (word 288):int64`,`out:int64`;
      `word(0xb06eb8+112):int64`,`lr:int64`;`state:int64`,`callerX19:int64`;`dst:int64`,`callerX20:int64`;
      `adapter:int64`,`callerX21:int64`;`peer:int64`,`callerX22:int64`;`private:int64`,`callerX23:int64`;
      `word_add local (word 432):int64`,`callerX29:int64`] (SPEC_ALL CANDIDATE_DH_ADAPTER_INSTALL_SAVED) in
  let h,a=strip_comb(concl first) and guard,e=dest_imp(concl last) in
  let _,b=strip_comb e and s,p=dest_abs(el 1 a) in
  let pre=mk_abs(s,mk_conj(p,`aligned_bytes_loaded s (word 0xb0ea80) candidate_dh_adapter_mc /\
    read X19 s=state /\ read X20 s=dst /\ read(memory :> bytes256 private) s=raw /\
    read(memory :> bytes64(word_add adapter (word 16))) s=obj /\
    read(memory :> bytes64(word_add adapter (word 24))) s=word 0xbae3e8 /\
    read(memory :> bytes64(word 0xbae418)) s=word 0xb41bd0 /\
    read(memory :> bytes256 state) s=ck /\
    read(memory :> bytes256(word_add state (word 32))) s=prior /\
    read(memory :> bytes256(word_add local (word 128))) s=pub /\
    read(memory :> bytes256(word_add local (word 160))) s=noise_handshake_public_hash prior pub /\
    read(memory :> bytes64(word_add local (word 440))) s=lr`)) in
  let post=mk_abs(s,mk_conj(snd(dest_abs(el 2 b)),`read(memory :> bytes256 state) s=ck /\
    read(memory :> bytes256(word_add state (word 32))) s=prior /\
    read(memory :> bytes256(word_add local (word 128))) s=pub /\
    read(memory :> bytes256(word_add local (word 160))) s=noise_handshake_public_hash prior pub /\
    read(memory :> bytes64(word_add local (word 440))) s=lr`)) in
  let writes=list_mk_icomb ",," [el 3 a;el 3 b] in
  let goal=mk_imp(mk_conj(guard,`nonoverlapping (local:int64,128) (word 0xb06eb8,1364) /\ nonoverlapping (local,128) (state,64)`),
    list_mk_comb(h,[hd a;pre;post;writes])) in
  let images=[AEAD_FINAL_CODE_IMAGE `candidate_dh_adapter_mc:byte list` CANDIDATE_DH_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `cipher_write_handshake_mc:byte list` NOISE_WRITER_PUBLIC_ENTRY_EXEC] in
  let rules=images @ [C_ARGUMENTS;ALL;ALLPAIRS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images;ALL_TAC] THEN MP_TAC(norm first) THEN ARM_BIGSTEP_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC "s1" THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN MP_TAC(norm last) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC "s2" THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
