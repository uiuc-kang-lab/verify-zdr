(* After the retiring setter returns, the public adapter writes the captured
   public key to its real caller, erases its private temporary and restores
   the registers used by the first transcript hash dispatch. *)
let CANDIDATE_PUBLIC_RETURN_TO_WRITER_HASH =
  let sp=`word_add local (word 112):int64` and pc=`0xb0ed6c` in
  let ret=SPECL [pc;`local:int64`;sp;`pub:int256`;`word_add local (word 416):int64`;
    `word(0xb06eb8+64):int64`;`state:int64`;`dst:int64`;`adapter:int64`;`peer:int64`] CANDIDATE_PUBLIC_RETURN in
  let call=SPECL [sp;`adapter:int64`;`state:int64`] CANDIDATE_NOISE_WRITER_MIX_PUBLIC_CALL in
  let guard,e=dest_imp(concl ret) and h,b=strip_comb(concl call) in
  let _,a=strip_comb e in
  let s,p=dest_abs(el 1 a) and _,q=dest_abs(el 2 b) in
  let pre=mk_abs(s,mk_conj(p,`aligned_bytes_loaded s (word 0xb06eb8) cipher_write_handshake_mc /\ read X23 s=private`)) in
  let post=mk_abs(s,mk_conj(q,`read X19 s=state /\ read X20 s=dst /\ read X21 s=adapter /\ read X22 s=peer /\
     read X23 s=private /\ read X29 s=word_add local (word 416) /\
     read(memory :> bytes256(word_add local (word 112))) s=pub /\ read(memory :> bytes256 local) s=word 0`)) in
  let g=`nonoverlapping (local:int64,144) (word 0xb06eb8,1364)` in
  let frame=list_mk_icomb ",," [el 3 a;el 3 b] in
  let goal=mk_imp(mk_conj(guard,g),list_mk_comb(h,[hd a;pre;post;frame])) in
  let images=[AEAD_FINAL_CODE_IMAGE `candidate_public_adapter_mc:byte list` CANDIDATE_PUBLIC_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `cipher_write_handshake_mc:byte list` NOISE_WRITER_PUBLIC_ENTRY_EXEC] in
  let rules=images @ [C_ARGUMENTS;ALL;ALLPAIRS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let invoke name th=MP_TAC(norm th) THEN (if is_imp(concl th) then ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] else ALL_TAC) THEN
    ARM_BIGSTEP_TAC CANDIDATE_PUBLIC_ADAPTER_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb0ed6c) candidate_public_adapter_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images;ALL_TAC] THEN invoke "s1" ret THEN invoke "s2" call THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
