(* Snow returns 255 after writing its 32-byte contribution. The adapter then
   installs the zero private key through the same real fixed-base setter.
   Its two stack temporaries and seven caller-save slots lie above that call. *)
let CANDIDATE_DH_ADAPTER_RESET_FROM_FIXED_BASE =
  let asp=`word_add ms (word 4992):int64` and source=`word 0x202d38:int64` in
  let domain=`noise_dh_reset_domain extra image` in
  let setup=REWRITE_RULE[EQ_REFL](SPECL[`0xb0ea80`;`obj:int64`] CANDIDATE_DH_ADAPTER_RESET) in
  let set=INST[domain,`D:armstate->bool`;source,`src:int64`;`word 0:int256`,`scalar:int256`;
    `word(0xb0ea80+164):int64`,`ret:int64`] (SPEC_ALL CANDIDATE_SNOW_SET_FROM_FIXED_BASE) in
  let guards,body=dest_imp(concl set) in
  let _,remaining=dest_conj guards in let _,tail=dest_conj remaining in
  let leaf,layout=dest_conj tail in
  let image_loaded=`aligned_bytes_loaded image (word 0xb41bd0) candidate_snow_set_mc /\
                    aligned_bytes_loaded image (word 0xb8d220) candidate_memcpy_mc` in
  let ro=dalek_region_layout noise_dh_reset_dirty `noise_dh_reset_regions extra` in
  let geometry=`nonoverlapping (ms:int64,5120) (obj:int64,64) /\
     ALLPAIRS nonoverlapping [(ms,4992);(obj,64)] [(word 0xb0ea80,476);(word 0x202d38,32)]` in
  let guard=list_mk_conj[leaf;layout;ro;image_loaded;geometry] in
  let conditions=ASSUME guard in let fx,x=CONJ_PAIR conditions in let lay,x=CONJ_PAIR x in
  let reg,x=CONJ_PAIR x in let images,_=CONJ_PAIR x in
  let stable=MP (SPEC_ALL NOISE_DH_RESET_DOMAIN_STABLE) reg in
  let big=noise_dh_reset_frame in
  let subset frame=prove(list_mk_icomb "subsumed" [frame;big],
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;
                MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC) in
  let narrow=`MAYCHANGE [SP;X18;X19;X29;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [memory :> bytes(ms,4992);memory :> bytes(obj,64)]` in
  let shrink=prove(`!D F C. (!s t:armstate. D s /\ F s t ==> D t) /\ C subsumed F
               ==> (!s t. D s /\ C s t ==> D t)`,REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  let small= MATCH_MP shrink (CONJ stable (subset narrow)) in
  let imgs=MP(SPECL[`extra:(int64#num)list`;`image:armstate`] NOISE_DH_RESET_DOMAIN_IMAGES) images in
  let native=MP set (CONJ small (CONJ imgs (CONJ fx lay))) in
  let protect th=BETA_RULE(MATCH_MP CANDIDATE_DOMAIN_FRAME_RULE (CONJ stable (CONJ (subset(rand(concl th))) th))) in
  let s=`s:armstate` in
  let saved=vsubst[asp,`sp:int64`] noise_dh_adapter_slots in
  let live=vsubst[asp,`asp:int64`] `aligned_bytes_loaded s (word 0xb0ea80) candidate_dh_adapter_mc /\
     read SP s=asp /\ read X19 s=out /\ read X21 s=obj /\ read X23 s=word 0xb41bd0 /\
     read X29 s=fp /\ noise_dh_lanes (word_add asp (word 32)) shared s` in
  let common=list_mk_conj[live;saved;mk_comb(domain,s)] in
  let pre=list_mk_conj[common;`read PC s=word(0xb0ea80+136) /\ read X0 s=word 255 /\
                                read(memory :> bytes256(word 0x202d38)) s=word 0`] in
  let post=list_mk_conj[common;`read PC s=word(0xb0ea80+164) /\ read X20 s=word 0 /\
                read(memory :> bytes256 obj) s=word 0 /\ read(memory :> bytes256(word_add obj (word 32))) s=point`] in
  let h,a=strip_comb body in let frame=`MAYCHANGE [X18;X20;X30] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(ms,4992);memory :> bytes(obj,64)]` in
  let goal=mk_imp(guard,list_mk_comb(h,[hd a;mk_abs(s,pre);mk_abs(s,post);frame])) in
  let defs=[ALLPAIRS;ALL;C_ARGUMENTS;noise_dh_lanes;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
    MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let step name th=MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE defs(protect th))) THEN
    ASM_REWRITE_TAC[] THEN ARM_BIGSTEP_TAC CANDIDATE_DH_ADAPTER_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,DISCH_TAC THEN REWRITE_TAC defs THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE defs) THEN ENSURES_INIT_TAC "s0" THEN
    step "s1" setup THEN step "s2" native THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC));;
