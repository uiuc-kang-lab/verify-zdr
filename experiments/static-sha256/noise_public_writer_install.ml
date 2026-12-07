(* From the upper writer's own entry, pass the clamped scalar and the proper
   Snow DH object to the first native setter. The caller's previous LR survives
   in the enclosing 400-byte frame. *)
let CANDIDATE_NOISE_WRITER_TO_PUBLIC_INSTALL =
  let sp=`word_add local (word 112):int64` in
  let outer=SPECL [sp;`adapter:int64`;`state:int64`;`private:int64`;`peer:int64`;`dst:int64`;`lr:int64`]
                CANDIDATE_NOISE_WRITER_PUBLIC_ENTRY in
  let inner=SPECL [`0xb0ed6c`;`local:int64`;`adapter:int64`;`obj:int64`;`private:int64`;sp;`raw:int256`;
                   `word_add local (word 416):int64`;`word(0xb06eb8+64):int64`;
                   `state:int64`;`dst:int64`;`adapter:int64`;`peer:int64`] CANDIDATE_PUBLIC_INSTALL in
  let g1,e=dest_imp(concl outer) and g2,f=dest_imp(concl inner) in
  let h,a=strip_comb e and _,b=strip_comb f in
  let s,p=dest_abs(el 1 a) and _,q=dest_abs(el 2 b) in
  let pre=mk_abs(s,mk_conj(p,`aligned_bytes_loaded s (word 0xb0ed6c) candidate_public_adapter_mc /\
     read(memory :> bytes256 private) s=raw /\ read(memory :> bytes64(word_add adapter (word 16))) s=obj /\
     read(memory :> bytes64(word_add adapter (word 24))) s=word 0xbae3e8 /\
     read(memory :> bytes64(word 0xbae418)) s=word 0xb41bd0`)) in
  let post=mk_abs(s,mk_conj(q,`read X23 s=private /\ read(memory :> bytes64(word_add local (word 424))) s=lr`)) in
  let layout=`nonoverlapping (local:int64,112) (word 0xb06eb8,1364) /\
         ALLPAIRS nonoverlapping [(word_add (local:int64) (word 112),400)]
          [(word 0xb0ed6c,312);(private,32);(adapter,32);(word 0xbae418,8)]` in
  let frame=list_mk_icomb ",," [el 3 a;el 3 b] in
  let goal=mk_imp(list_mk_conj[g1;g2;layout],list_mk_comb(h,[hd a;pre;post;frame])) in
  let images=[AEAD_FINAL_CODE_IMAGE `candidate_public_adapter_mc:byte list` CANDIDATE_PUBLIC_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `cipher_write_handshake_mc:byte list` NOISE_WRITER_PUBLIC_ENTRY_EXEC] in
  let rules=images @ [C_ARGUMENTS;ALL;ALLPAIRS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let invoke name th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images;ALL_TAC] THEN invoke "s1" outer THEN invoke "s2" inner THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
