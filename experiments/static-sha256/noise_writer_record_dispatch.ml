(* The three HMACs leave T1 and T2 in different stack slots. Follow both
   through the copy and wipe, and through the setter's actual indirect BL. *)
let CANDIDATE_NOISE_WRITER_RECORD_DISPATCH =
  let ms=`word_sub sp (word 720):int64` in
  let t1=`word(FST(noise_hkdf_sha256 k input)):int256`
  and t2=`word(SND(noise_hkdf_sha256 k input)):int256` in
  let half w n=mk_icomb(mk_icomb(`word_subword:256 word->num#num->int128`,w),mk_pair(mk_small_numeral n,`128`)) in
  let rules=[NOISE_DH_WRITE_IMAGE;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
    MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;C_ARGUMENTS;
    WORD_RULE `word_add (word_sub sp (word 720)) (word 720):int64=sp`;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let stack_offsets=map (fun n->WORD_RULE(vsubst[mk_small_numeral(720+n),`a:num`;mk_small_numeral n,`b:num`]
    `word_add (word_sub sp (word 720)) (word a):int64=word_add sp (word b)`)) [64;128;144;160;256;272;304] in
  let norm=REWRITE_RULE stack_offsets o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let hkdf=norm(INST[ms,`ms:int64`;`hashobj:int64`,`obj:int64`;`state:int64`,`ck:int64`]
                     (SPEC_ALL CANDIDATE_NOISE_WRITER_HKDF_RECORD_FRAME)) in
  let copy=norm(SPECL[`0xb06eb8`;`sp:int64`;half t2 0;half t2 128;half t1 0;half t1 128]
    CANDIDATE_NOISE_WRITER_RECORD_KEY_COPY)
  and install=norm(SPECL[`0xb06eb8`;`sp:int64`;`receiver:int64`;`cipher:int64`;half t2 0;half t2 128]
    CANDIDATE_NOISE_WRITER_RECORD_CIPHER_INSTALL) in
  let g1,e=dest_imp(concl hkdf) and g2,_=dest_imp(concl copy) and g3,_=dest_imp(concl install) in
  let h,a=strip_comb e in let s,p=dest_abs(el 1 a) in
  let fixed=`aligned_bytes_loaded s (word 0xb4153c) clear_bytes_mc /\
    aligned_bytes_loaded s (word 0xb41e90) cipher_set_mc /\
    read(memory :> bytes64(word_add receiver (word 40))) s=cipher /\
    read(memory :> bytes64(word_add receiver (word 48))) s=word 0xbae4f8 /\
    read(memory :> bytes64(word 0xbae518)) s=word 0xb41e90` in
  let saved=`read X20 s=dst /\ read(memory :> bytes256 sp) s=pub /\
    read(memory :> bytes256(word_add sp (word 32))) s=transcript /\
    read(memory :> bytes64(word_add sp (word 312))) s=lr` in
  let post=vsubst[t1,`first:int256`;t2,`second:int256`] `read PC s=word(0xb06eb8+488) /\ read SP s=sp /\
    read X19 s=state /\ read X21 s=receiver /\ read X22 s=cipher /\ read X23 s=word 0xbae4f8 /\
    read X24 s=word_add sp (word 160) /\ read X25 s=word 0xb41e90 /\ read X29 s=word_add sp (word 304) /\
    read(memory :> bytes256(word_add sp (word 96))) s=first /\ read(memory :> bytes256 cipher) s=second` in
  let separation= `ALLPAIRS nonoverlapping
     [(word_sub sp (word 720):int64,720);(hashobj,105);(cipher,32)]
     [(sp,400);(word 0xb06eb8,1364);(word 0xb41e90,12);(word 0xb4153c,24);(receiver,56);(word 0xbae518,8)]` in
  let frame=`MAYCHANGE [X18;X22;X23;X24;X25;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(word_sub sp (word 720),720);memory :> bytes(hashobj,105);
                memory :> bytes(word_add sp (word 96),208);memory :> bytes(cipher,32)]` in
  let goal=mk_imp(list_mk_conj[g1;g2;g3;separation],list_mk_comb(h,[hd a;
    mk_abs(s,list_mk_conj[p;fixed;saved]);mk_abs(s,mk_conj(post,saved));frame])) in
  let images=[NATIVE_CIPHER_SET_IMAGE;CIPHER_HKDF_CLEAR_IMAGE;noise_snow_image_read cipher_write_handshake_mc] in
  let invoke th guard label=MP_TAC(REWRITE_RULE images(MP th guard)) THEN
    ARM_BIGSTEP_TAC CIPHER_WRITER_AFTER_HKDF_EXEC label THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  let limbs tool address value=let th=SPECL[address;value;`s1:armstate`] tool in
    MP_TAC(norm(REWRITE_RULE[noise_dh_lanes] th)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC in
  GEN_ALL(prove(goal,DISCH_THEN(fun gs->let a,b=CONJ_PAIR gs in let c,b=CONJ_PAIR b in let d,g=CONJ_PAIR b in
    STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] a) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] c) THEN STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] d) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ALL;ALLPAIRS] g) THEN REWRITE_TAC(rules @ images) THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0xb06eb8) cipher_write_handshake_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images;ALL_TAC] THEN invoke hkdf a "s1" THEN
    limbs NOISE_DH_LANES_FROM_NUMBER `word_add sp (word 256):int64` `FST(noise_hkdf_sha256 k input)` THEN
    limbs NOISE_DH_LANES_FROM_NUMBER `word_add sp (word 128):int64` `SND(noise_hkdf_sha256 k input)` THEN
    invoke copy c "s2" THEN invoke install d "s3" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[GSYM NOISE_DH_LANES;noise_dh_lanes;WORD_ADD_ASSOC_CONSTS;ARITH])));;
