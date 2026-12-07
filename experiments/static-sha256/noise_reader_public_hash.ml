(* The first transcript mix in read_handshake_message hashes the old digest
   and wire public key, then passes that same public key to the DH adapter. *)
let noise_reader_public_hash operation digest domain static_rules =
  let sp=`word_add ms (word 528):int64` and pc=`0xb06660` in
  let first=INST [sp,`sp:int64`;pc,`pc:num`] (SPEC_ALL CANDIDATE_NOISE_READER_WIRE_ENTRY) in
  let hash=INST [`ad:int256`,`prior:int256`;`adapter:int64`,`receiver:int64`;`shaobj:int64`,`obj:int64`;
      `word_add state (word 32):int64`,`left:int64`;`word_add ms (word 656):int64`,`right:int64`;
      `word_add ms (word 688):int64`,`out:int64`;`word(0xb06660+96):int64`,`lr:int64`]
    (SPEC_ALL operation) in
  let finish=SPECL [pc;sp;`adapter:int64`;`secret:int64`] CANDIDATE_READER_DH_CALL in
  let pg,pe=dest_imp(concl first) and hg,_=dest_imp(concl hash) and _,fe=dest_imp(concl finish) in
  let h,a=strip_comb pe in let s,b=dest_abs(el 1 a) in
  let geom=`ALLPAIRS nonoverlapping [(ms:int64,1184);(shaobj,105)]
     [(word 0xb06660:int64,2136);(state,64);(packet,48);(word_add adapter (word 32),8);
      (word 0xb0ec5c,272);(word 0xb4282c,36);(word 0xb42750,220);(word 0xb42850,492);(word 0xb8d220,188);
      (word 0xb8d3b0,128);(word 0xb4787c,7880);(word 0x200600,16);(word 0x202d18,16);(word 0x202d28,16)] /\
     nonoverlapping (ms,1184) (shaobj,105)` in
  let fields=vsubst[s,`s:armstate`] `read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state (word 32))) s=ad` in
  let dhpost=rhs(concl(BETA_CONV(mk_comb(el 2(snd(strip_comb fe)),s)))) in
  let extra=vsubst[s,`s:armstate`;digest,`value:int256`]
   `read SP s=word_add ms (word 528) /\ read X29 s=word_add ms (word 1088) /\ read X19 s=out /\ read X20 s=state /\
    read X21 s=packet /\ read X22 s=adapter /\ read X23 s=secret /\ read(memory :> bytes256(word_add ms (word 656))) s=peer /\
    read(memory :> bytes256(word_add ms (word 688))) s=value /\ read(memory :> bytes128(word_add packet (word 32))) s=tag` in
  let slots=vsubst[sp,`sp:int64`;s,`s:armstate`] noise_reader_public_slots in
  let frame=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(ms,1184);memory :> bytes(shaobj,105)]` in
  let goal=mk_imp(list_mk_conj[pg;hg;geom],list_mk_comb(h,[hd a;mk_abs(s,list_mk_conj[b;fields;mk_comb(domain,s)]);
          mk_abs(s,list_mk_conj[dhpost;extra;slots;fields]);frame])) in
  let rules=static_rules @ [NOISE_HANDSHAKE_WIRE_FIELDS;ALLPAIRS;ALL;C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
    MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let apply name th=
    let cut=CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE rules th) in
    MP_TAC cut THEN
    (if is_imp(concl cut) then ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE (ALIGNED_WORD_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] else ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC NOISE_READER_PUBLIC_FRONT_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    apply "s1" first THEN apply "s2" hash THEN apply "s3" finish THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;

let CANDIDATE_NOISE_READER_HASH_TO_DH =
  noise_reader_public_hash CANDIDATE_HASH_32_32_WORDS `noise_handshake_public_hash ad peer`
    `\s. candidate_hmac_value_domain adapter shaobj s` noise_reader_sha_images;;
