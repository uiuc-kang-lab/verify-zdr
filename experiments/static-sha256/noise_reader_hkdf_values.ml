(* The reader's native extract and expand place T1 at +464 and T2 at +384.
   The narrowed caller frame excludes the peer, transcript and ABI save area. *)
let noise_reader_hkdf_saved_values narrow =
  let sp=`word_add ms (word 720):int64` in
  let th=REWRITE_RULE[NOISE_DH_READ_IMAGE] (SPEC_ALL narrow) in
  let hg,he=dest_imp(concl th) in let h,a=strip_comb he in
  let geom=`nonoverlapping (ms:int64,1376) (obj,105) /\
    ALLPAIRS nonoverlapping [(ms,1376);(obj,105)] [(word 0xb06660:int64,2136);(ck,64);(packet,48)]` in
  let saved=mk_conj(vsubst[sp,`sp:int64`] noise_reader_public_slots,
    vsubst[sp,`sp:int64`] `read X19 s=out /\ read X20 s=ck /\ read X21 s=packet /\ read X22 s=receiver /\ read X23 s=private /\
       read X29 s=word_add sp (word 560) /\ read(memory :> bytes256 ck) s=k /\
       read(memory :> bytes256(word_add sp (word 128))) s=peer /\ read(memory :> bytes256(word_add sp (word 160))) s=ad /\
       read(memory :> bytes256(word_add ck (word 32))) s=prior /\ read(memory :> bytes128(word_add packet (word 32))) s=tag`) in
  let result=vsubst[sp,`sp:int64`] `read(memory :> bytes256(word_add sp (word 464))) s = word(FST(noise_hkdf_sha256 k input)) /\
                                      read(memory :> bytes256(word_add sp (word 384))) s = word(SND(noise_hkdf_sha256 k input))` in
  let extend q fields=let s,b=dest_abs q in mk_abs(s,mk_conj(b,vsubst[s,`s:armstate`] fields)) in
  let goal=mk_imp(mk_conj(hg,geom),list_mk_comb(h,[hd a;extend (el 1 a) saved;extend (el 2 a) (mk_conj(saved,result));el 3 a])) in
  let rules=[ALLPAIRS;ALL;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
             MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN ARM_BIGSTEP_TAC NOISE_READER_DH_CALLER_EXEC "s1" THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC CIPHER_HKDF_KEY_WORD THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_NOISE_READER_HKDF_SAVED_VALUES =
  noise_reader_hkdf_saved_values CANDIDATE_HKDF_READ_TRANSCRIPT_FRAME;;
