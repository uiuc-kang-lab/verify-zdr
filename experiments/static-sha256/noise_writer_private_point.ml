(* The private adapter's 128-byte frame places its first fixed-base argument
   16 bytes lower than the corresponding argument in the public adapter. *)
let CANDIDATE_NOISE_WRITER_PRIVATE_POINT_RETURN =
  let first=INST [`word_add ms (word 16):int64`,`ms:int64`]
    (SPEC_ALL(noise_writer_bind_fixed_images CANDIDATE_NOISE_WRITER_ENTRY_TO_PRIVATE_INSTALL)) in
  let physical=noise_bind_fixed_images `[(ms:int64,4992);(obj,64)]` 2 CANDIDATE_SNOW_SET_FROM_FIXED_BASE in
  let method_=INST [`word_add ms (word 4992):int64`,`src:int64`;`dalek_clamped_scalar raw`,`scalar:int256`;
    `word(0xb0ea80+100):int64`,`ret:int64`;`pub:int256`,`point:int256`] (SPEC_ALL physical) in
  let g1,e=dest_imp(concl first) and g2,_=dest_imp(concl method_) in let h,a=strip_comb e in
  let s,p=dest_abs(el 1 a) and asp=`word_add ms (word 4992):int64` in
  let static=`aligned_bytes_loaded s (word 0xb0ea80) candidate_dh_adapter_mc /\
     noise_writer_fixed_images s /\ read(memory :> bytes64(word 0xbae438)) s=word 0xb41b34 /\
     read(memory :> bytes256 peer) s=peerkey` in
  let pre=mk_abs(s,mk_conj(p,static)) in
  let saved=vsubst [asp,`sp:int64`;`word(0xb06eb8+112):int64`,`lr:int64`;`state:int64`,`callerX19:int64`;
    `dst:int64`,`callerX20:int64`;`adapter:int64`,`callerX21:int64`;`peer:int64`,`callerX22:int64`;
    `private:int64`,`callerX23:int64`;`word_add ms (word 5424):int64`,`callerX29:int64`] noise_dh_adapter_slots in
  let post=mk_abs(s,list_mk_conj[static;saved;`read PC s=word(0xb0ea80+100) /\ read SP s=word_add ms (word 4992) /\
     read X19 s=word_add ms (word 5280) /\ read X20 s=peer /\ read X21 s=obj /\ read X22 s=word 0xbae3e8 /\
     read X23 s=word 0xb41bd0 /\ read X29 s=word_add ms (word 5056) /\
     read(memory :> bytes256 obj) s=dalek_clamped_scalar raw /\ read(memory :> bytes256(word_add obj (word 32))) s=pub /\
     read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state (word 32))) s=prior /\
     read(memory :> bytes256(word_add ms (word 5120))) s=pub /\
     read(memory :> bytes256(word_add ms (word 5152))) s=noise_handshake_public_hash prior pub /\
     read(memory :> bytes64(word_add ms (word 5432))) s=lr`]) in
  let writes=`[(ms:int64,5520);(obj,64);(shaobj,105)]` in
  let layout=dalek_region_layout writes (mk_list(dest_list noise_writer_fixed_regions @
    dest_list `[(word 0xb0ea80:int64,476);(word 0xb06eb8,1364);(word 0xbae438,8);(peer,32);(state,64)]`,`:int64#num`)) in
  let frame=list_mk_icomb ",," [el 3 a;rand(snd(dest_imp(concl method_)))] in
  let goal=mk_imp(list_mk_conj[g1;g2;layout;`nonoverlapping(ms:int64,5520)(obj,64)`],list_mk_comb(h,[hd a;pre;post;frame])) in
  let images=[AEAD_FINAL_CODE_IMAGE `candidate_snow_set_mc:byte list` CANDIDATE_SNOW_SET_EXEC;
              AEAD_FINAL_CODE_IMAGE `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC;
              AEAD_FINAL_CODE_IMAGE `candidate_dh_adapter_mc:byte list` CANDIDATE_DH_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `cipher_write_handshake_mc:byte list` NOISE_WRITER_PUBLIC_ENTRY_EXEC] in
  let rules=images @ [noise_writer_fixed_images;ALL;ALLPAIRS;C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
    MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let invoke st th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC NOISE_WRITER_PUBLIC_ENTRY_EXEC st THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
      [ASM_REWRITE_TAC images;ALL_TAC] THEN invoke "s1" first THEN invoke "s2" method_ THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
