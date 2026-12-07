(* The writer enters its private DH adapter with the same private input
   whose public key it mixed into the transcript. The adapter reclamps
   that immutable input and dispatches to the linked Snow setter. *)
let CANDIDATE_NOISE_WRITER_ENTRY_TO_PRIVATE_INSTALL =
  let first=SPEC_ALL CANDIDATE_NOISE_WRITER_ENTRY_TO_DH_FROM_FIXED_BASE in
  let last=INST [`0xb0ea80`,`pc:num`;`word_add ms (word 4976):int64`,`sp:int64`;
    `word_add ms (word 5264):int64`,`out:int64`;`word(0xb06eb8+112):int64`,`lr:int64`;
    `state:int64`,`callerX19:int64`;`dst:int64`,`callerX20:int64`;`adapter:int64`,`callerX21:int64`;
    `peer:int64`,`callerX22:int64`;`private:int64`,`callerX23:int64`;`word_add ms (word 5408):int64`,`callerX29:int64`]
    (SPEC_ALL CANDIDATE_DH_ADAPTER_INSTALL_SAVED) in
  let g1,e=dest_imp(concl first) and g2,f=dest_imp(concl last) in
  let h,a=strip_comb e and _,b=strip_comb f in
  let s,p=dest_abs(el 1 a) and _,q=dest_abs(el 2 b) in
  let pre=mk_abs(s,mk_conj(p,`aligned_bytes_loaded s (word 0xb0ea80) candidate_dh_adapter_mc`)) in
  let post=mk_abs(s,mk_conj(q,`read(memory :> bytes256 state) s=ck /\
    read(memory :> bytes256(word_add state (word 32))) s=prior /\
    read(memory :> bytes256(word_add ms (word 5104))) s=pub /\
    read(memory :> bytes256(word_add ms (word 5136))) s=noise_handshake_public_hash prior pub /\
    read(memory :> bytes64(word_add ms (word 5416))) s=lr`)) in
  let writes=list_mk_icomb ",," [el 3 a;el 3 b] in
  let layout=`ALLPAIRS nonoverlapping [(ms:int64,5504);(obj,64);(shaobj,105)]
    [(word 0xb0ea80,476);(word 0xb06eb8,1364);(private,32);(adapter,32);(word 0xbae418,8);(state,64)]` in
  let goal=mk_imp(list_mk_conj[g1;g2;layout],list_mk_comb(h,[hd a;pre;post;writes])) in
  let images=[AEAD_FINAL_CODE_IMAGE `candidate_dh_adapter_mc:byte list` CANDIDATE_DH_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `cipher_write_handshake_mc:byte list` NOISE_WRITER_PUBLIC_ENTRY_EXEC] in
  let rules=images @ [C_ARGUMENTS;ALL;ALLPAIRS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
    MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let invoke name th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images;ALL_TAC] THEN invoke "s1" first THEN invoke "s2" last THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
