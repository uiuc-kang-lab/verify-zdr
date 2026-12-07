(* The upper writer first computes its public key, mixes it into the
   transcript, and dispatches the private/peer pointers to DH. The two
   Snow set calls are explicit to expose the fixed-base arithmetic boundary. *)
let CLIENT_WRITER_ENTRY_TO_DH_SAVED_FROM_SET =
  let local=`word_add ms (word 4992):int64` and sp=`word_add ms (word 5072):int64` in
  let first=SPECL [`0x3849a4`;sp;`adapter:int64`;`state:int64`;`private:int64`;`peer:int64`;`dst:int64`;`lr:int64`] CLIENT_NOISE_WRITER_PUBLIC_CALL in
  let public=INST [local,`sp:int64`;`ms:int64`,`scratch:int64`;`4992`,`depth:num`;`word_add ms(word 5088):int64`,`out:int64`;
    `word_add ms (word 5376):int64`,`fp:int64`;`word(0x3849a4+56):int64`,`lr:int64`;
    `state:int64`,`r19:int64`;`dst:int64`,`r20:int64`;`adapter:int64`,`r21:int64`;`peer:int64`,`r22:int64`]
    (SPEC_ALL CLIENT_PUBLIC_ADAPTER_FROM_SET) in
  let mix=INST [`word_add ms (word 4528):int64`,`ms:int64`;`shaobj:int64`,`obj:int64`;
                `adapter:int64`,`receiver:int64`;`private:int64`,`raw:int64`] (SPEC_ALL CANDIDATE_CLIENT_WRITER_PUBLIC_MIX) in
  let g1,e=dest_imp(concl first) and g2,_=dest_imp(concl public) and g3,f=dest_imp(concl mix) in
  let h,a=strip_comb e and _,b=strip_comb f and _,p=strip_comb(snd(dest_imp(concl public))) in
  let s,incoming=dest_abs(el 1 a) in
  let pre=mk_abs(s,mk_conj(incoming,`D (s:armstate) /\ client_initial_sha_domain adapter shaobj s /\
    aligned_bytes_loaded s (word 0x5139b8) client_public_adapter_mc /\
    aligned_bytes_loaded s (word 0x514368) client_snow_pubkey_mc /\
    read(memory :> bytes64(word_add adapter (word 16))) s=obj /\
    read(memory :> bytes64(word_add adapter (word 24))) s=word 0x5f0c20 /\
    read(memory :> bytes64(word 0x5f0c50)) s=word 0x514258 /\ read(memory :> bytes64(word 0x5f0c60)) s=word 0x514368 /\
    read(memory :> bytes256(word 0x22e340)) s=word 0 /\ read(memory :> bytes256 private) s=raw /\
    read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state (word 32))) s=prior`)) in
  let caller_stable=vsubst[el 3 a,`writes:armstate->armstate->bool`] `!s:armstate. !t:armstate. D s /\ writes s t ==> D t` in
  let layout=`ALLPAIRS nonoverlapping [(ms:int64,5440);(obj,64);(shaobj,105)]
    [(word 0x3849a4,784);(word 0x5139b8,304);(word 0x514368,12);(word 0x5f0c50,8);(word 0x5f0c60,8);
     (word 0x22e340,32);(adapter,48);(private,32);(state,64);
     (word 0x51372c,164);(word 0x514eb4,36);(word 0x514dd8,220);(word 0x514ed8,492);(word 0x56c2f0,188);
     (word 0x56c480,128);(word 0x51a1fc,7880);(word 0x201710,16);(word 0x22e2e0,16);(word 0x22e2f0,16);(word 0x5f0cd0,8);(word 0x5f0cd8,8);(word 0x5f0ce0,8)] /\
     nonoverlapping (ms,5440) (obj,64) /\ nonoverlapping (ms,5440) (shaobj,105) /\ nonoverlapping (obj,64) (shaobj,105)` in
  let _,final=dest_abs(el 2 b) in
  let saved_post=mk_abs(s,mk_conj(final,`read X19 s=state /\ read X20 s=dst /\ read X21 s=adapter /\ read X22 s=peer /\
    read X23 s=private /\ read X29 s=word_add ms (word 5376) /\ read(memory :> bytes64(word_add ms(word 5384))) s=lr /\
    read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state(word 32))) s=prior /\
    read(memory :> bytes256 private) s=raw /\ read(memory :> bytes64(word_add adapter(word 16))) s=obj /\
    read(memory :> bytes64(word_add adapter(word 24))) s=word 0x5f0c20 /\ read(memory :> bytes64(word 0x5f0c50)) s=word 0x514258`)) in
  let frame=list_mk_icomb ",," [el 3 a;list_mk_icomb ",," [el 3 p;el 3 b]] in
  let goal=mk_imp(list_mk_conj[g1;g2;g3;caller_stable;layout],list_mk_comb(h,[hd a;pre;saved_post;frame])) in
  let images=[AEAD_FINAL_CODE_IMAGE `client_public_adapter_mc:byte list` CLIENT_PUBLIC_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `client_snow_pubkey_mc:byte list` CLIENT_SNOW_PUBKEY_EXEC;
              AEAD_FINAL_CODE_IMAGE `client_noise_writer_mc:byte list` CLIENT_NOISE_WRITER_EXEC] in
  let lengths=map fst [CLIENT_INITIAL_HASH_EXEC;CLIENT_SHA256_RESET_EXEC;CLIENT_SHA_INPUT_PREFIX_EXEC;CLIENT_SHA_RESULT_EXEC;
                  CANDIDATE_MEMCPY_EXEC;CANDIDATE_MEMSET_EXEC;CANDIDATE_COMPRESS_EXEC] in
  let rules=images @ lengths @ [client_initial_sha_domain;SHA_STREAM_CODE_IMAGE;C_ARGUMENTS;ALL;ALLPAIRS;
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;
    SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV (NUM_ADD_CONV ORELSEC WORD_NUM_RED_CONV)) o REWRITE_RULE rules in
  let lift leaf= W(fun (asl,_)->
    let stable=snd(find(fun (_,a)->aconv(concl a)(concl(norm(ASSUME caller_stable)))) asl) in
    MP_TAC(BETA_RULE(MATCH_MP CANDIDATE_DOMAIN_FRAME_RULE (CONJ stable (CONJ (ISPEC(rand(concl leaf)) SUBSUMED_REFL) leaf))))) in
  let invoke st carry th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    (if carry then DISCH_THEN lift else ALL_TAC) THEN ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC st THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV (NUM_ADD_CONV ORELSEC WORD_NUM_RED_CONV)) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN invoke "s1" true first THEN invoke "s2" false public THEN invoke "s3" false mix THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

(* Replace both Snow method executions in the writer entry proof by their
   actual native fixed-base calls. They run on the installed and retired
   scalars respectively, each with the same real 4,992-byte setter stack. *)
let CLIENT_WRITER_ENTRY_TO_DH_SAVED_FROM_FIXED_BASE =
  let writer=SPEC_ALL CLIENT_WRITER_ENTRY_TO_DH_SAVED_FROM_SET in
  let premise,_=dest_imp(concl writer) in
  let terms=conjuncts premise in
  let is_execution t=let h,_=strip_comb t in is_const h && fst(dest_const h)="ensures" in
  let calls,other=partition is_execution terms in
  if length calls<>2 then failwith "expected both native Snow setters" else
  let refine=map (fun t->PART_MATCH (snd o dest_imp) CLIENT_SNOW_SET_FROM_FIXED_BASE t) calls in
  let fixed=itlist (union o conjuncts o fst o dest_imp o concl) refine other in
  let guard=list_mk_conj fixed in
  let facts=CONJUNCTS(ASSUME guard) in
  let rec from facts t=
    if is_conj t then let a,b=dest_conj t in CONJ(from facts a)(from facts b)
    else let th=find (fun th->aconv(concl th)t) facts in EQ_MP(ALPHA(concl th)t) th in
  let setters=map(fun th->MP th (from facts (fst(dest_imp(concl th))))) refine in
  GEN_ALL(DISCH guard (MP writer (from (setters @ facts) premise)));;


let CLIENT_WRITER_TO_DH_SAVED_LINKED =
 let areas=`[(ms:int64,5440);(obj,64);(shaobj,105)]` in
 let th=SPEC_ALL CLIENT_WRITER_ENTRY_TO_DH_SAVED_FROM_FIXED_BASE in
 let g,_=dest_imp(concl th) in
 let domains=filter (fun t->is_forall t && vfree_in `D:armstate->bool` t) (conjuncts g) in
 if length domains<>4 then failwith ("unexpected lifetime count "^string_of_int(length domains)) else
 client_noise_bind_fixed_images areas 4 th;;

(* The adapter stores the RFC-clamped private key. The Montgomery wrapper
   clamps its private input again before the 255 rounds. *)
let CLIENT_DH_CLAMP_IDEMPOTENT = prove
 (`!raw:int256. dalek_clamped_scalar(dalek_clamped_scalar raw)=dalek_clamped_scalar raw`,
  REWRITE_TAC[dalek_clamped_scalar] THEN CONV_TAC NUM_REDUCE_CONV THEN GEN_TAC THEN BITBLAST_TAC);;

let CLIENT_DH_RFC7748_RECLAMP = prove
 (`!raw peer:int256. x25519_rfc7748_value (dalek_clamped_scalar raw) peer = x25519_rfc7748_value raw peer`,
  REWRITE_TAC[x25519_rfc7748_value;x25519_projective;CLIENT_DH_CLAMP_IDEMPOTENT]);;

(* The writer enters its private DH adapter with the same private input
   whose public key it mixed into the transcript. The adapter reclamps
   that immutable input and dispatches to the linked Snow setter. *)
let CLIENT_NOISE_WRITER_ENTRY_TO_PRIVATE_INSTALL =
  let first=SPEC_ALL CLIENT_WRITER_ENTRY_TO_DH_SAVED_FROM_FIXED_BASE in
  let last=INST [`0x513550`,`pc:num`;`word_add ms (word 4944):int64`,`sp:int64`;
    `word_add ms (word 5296):int64`,`out:int64`;`word(0x3849a4+104):int64`,`lr:int64`;
    `state:int64`,`callerX19:int64`;`dst:int64`,`callerX20:int64`;`adapter:int64`,`callerX21:int64`;
    `peer:int64`,`callerX22:int64`;`private:int64`,`callerX23:int64`;`word_add ms (word 5376):int64`,`callerX29:int64`]
    (SPEC_ALL CLIENT_DH_ADAPTER_INSTALL_SAVED) in
  let g1,e=dest_imp(concl first) and g2,f=dest_imp(concl last) in
  let h,a=strip_comb e and _,b=strip_comb f in
  let s,p=dest_abs(el 1 a) and _,q=dest_abs(el 2 b) in
  let pre=mk_abs(s,mk_conj(p,`aligned_bytes_loaded s (word 0x513550) client_dh_adapter_mc`)) in
  let post=mk_abs(s,mk_conj(q,`read(memory :> bytes256 state) s=ck /\
    read(memory :> bytes256(word_add state (word 32))) s=prior /\
    read(memory :> bytes256(word_add ms (word 5088))) s=pub /\
    read(memory :> bytes256(word_add ms (word 5120))) s=noise_handshake_public_hash prior pub /\
    read(memory :> bytes64(word_add ms (word 5384))) s=lr`)) in
  let writes=list_mk_icomb ",," [el 3 a;el 3 b] in
  let layout=`ALLPAIRS nonoverlapping [(ms:int64,5440);(obj,64);(shaobj,105)]
    [(word 0x513550,476);(word 0x3849a4,784);(private,32);(adapter,32);(word 0x5f0c50,8);(state,64)]` in
  let goal=mk_imp(list_mk_conj[g1;g2;layout],list_mk_comb(h,[hd a;pre;post;writes])) in
  let images=[AEAD_FINAL_CODE_IMAGE `client_dh_adapter_mc:byte list` CLIENT_DH_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `client_noise_writer_mc:byte list` CLIENT_NOISE_WRITER_EXEC] in
  let rules=images @ [C_ARGUMENTS;ALL;ALLPAIRS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;
    MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let invoke name th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC name THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
     [ASM_REWRITE_TAC images THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN invoke "s1" first THEN invoke "s2" last THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

(* The private adapter's 128-byte frame places its first fixed-base argument
   48 bytes lower than the corresponding argument in the public adapter. *)
let CLIENT_NOISE_WRITER_PRIVATE_POINT_RETURN =
  let first=INST [`word_add ms (word 48):int64`,`ms:int64`]
    (SPEC_ALL(client_noise_bind_fixed_images `[(ms:int64,5440);(obj,64);(shaobj,105)]` 4 CLIENT_NOISE_WRITER_ENTRY_TO_PRIVATE_INSTALL)) in
  let physical=client_noise_bind_fixed_images `[(ms:int64,4992);(obj,64)]` 2 CLIENT_SNOW_SET_FROM_FIXED_BASE in
  let method_=INST [`word_add ms (word 4992):int64`,`src:int64`;`dalek_clamped_scalar raw`,`scalar:int256`;
    `word(0x513550+100):int64`,`ret:int64`;`pub:int256`,`point:int256`] (SPEC_ALL physical) in
  let g1,e=dest_imp(concl first) and g2,_=dest_imp(concl method_) in let h,a=strip_comb e in
  let s,p=dest_abs(el 1 a) and asp=`word_add ms (word 4992):int64` in
  let static=`aligned_bytes_loaded s (word 0x513550) client_dh_adapter_mc /\
     client_noise_writer_fixed_images s /\ read(memory :> bytes64(word 0x5f0c70)) s=word 0x5141bc /\
     read(memory :> bytes256 peer) s=peerkey` in
  let pre=mk_abs(s,mk_conj(p,static)) in
  let saved=vsubst [asp,`sp:int64`;`word(0x3849a4+104):int64`,`lr:int64`;`state:int64`,`callerX19:int64`;
    `dst:int64`,`callerX20:int64`;`adapter:int64`,`callerX21:int64`;`peer:int64`,`callerX22:int64`;
    `private:int64`,`callerX23:int64`;`word_add ms (word 5424):int64`,`callerX29:int64`] client_noise_dh_adapter_slots in
  let post=mk_abs(s,list_mk_conj[static;saved;`read PC s=word(0x513550+100) /\ read SP s=word_add ms (word 4992) /\
     read X19 s=word_add ms (word 5344) /\ read X20 s=peer /\ read X21 s=obj /\ read X22 s=word 0x5f0c20 /\
     read X23 s=word 0x514258 /\ read X29 s=word_add ms (word 5056) /\
     read(memory :> bytes256 obj) s=dalek_clamped_scalar raw /\ read(memory :> bytes256(word_add obj (word 32))) s=pub /\
     read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state (word 32))) s=prior /\
     read(memory :> bytes256(word_add ms (word 5136))) s=pub /\
     read(memory :> bytes256(word_add ms (word 5168))) s=noise_handshake_public_hash prior pub /\
     read(memory :> bytes64(word_add ms (word 5432))) s=lr`]) in
  let writes=`[(ms:int64,5488);(obj,64);(shaobj,105)]` in
  let layout=dalek_region_layout writes (mk_list(dest_list client_noise_writer_fixed_regions @
    dest_list `[(word 0x513550:int64,476);(word 0x3849a4,784);(word 0x5f0c70,8);(peer,32);(state,64)]`,`:int64#num`)) in
  let frame=list_mk_icomb ",," [el 3 a;rand(snd(dest_imp(concl method_)))] in
  let goal=mk_imp(list_mk_conj[g1;g2;layout;`nonoverlapping(ms:int64,5488)(obj,64)`],list_mk_comb(h,[hd a;pre;post;frame])) in
  let images=[AEAD_FINAL_CODE_IMAGE `client_snow_set_mc:byte list` CLIENT_SNOW_SET_EXEC;
              AEAD_FINAL_CODE_IMAGE `candidate_memcpy_mc:byte list` CANDIDATE_MEMCPY_EXEC;
              AEAD_FINAL_CODE_IMAGE `client_dh_adapter_mc:byte list` CLIENT_DH_ADAPTER_EXEC;
              AEAD_FINAL_CODE_IMAGE `client_noise_writer_mc:byte list` CLIENT_NOISE_WRITER_EXEC] in
  let rules=images @ [client_noise_writer_fixed_images;ALL;ALLPAIRS;C_ARGUMENTS;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
    MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let invoke st th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC st THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  GEN_ALL(prove(goal,REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
      [ASM_REWRITE_TAC images THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN invoke "s1" first THEN invoke "s2" method_ THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;

(* Both calls made below the public adapter and both calls below the private
   adapter use their respective linked fixed-base entries. The variable-base
   contribution itself is the native RFC 7748 execution for these inputs. *)
let CLIENT_NOISE_WRITER_SHARED_SECRET =
  let first=SPEC_ALL CLIENT_NOISE_WRITER_PRIVATE_POINT_RETURN in
  let last=INST[`peer:int64`,`peerbuf:int64`;`word_add ms (word 5344):int64`,`tagged:int64`;
    `dalek_clamped_scalar raw`,`seedvalue:int256`;`peerkey:int256`,`raw:int256`;`retired:int256`,`point:int256`;
    `word(0x3849a4+104):int64`,`lr:int64`;`state:int64`,`callerX19:int64`;`dst:int64`,`callerX20:int64`;
    `adapter:int64`,`callerX21:int64`;`peer:int64`,`callerX22:int64`;`private:int64`,`callerX23:int64`;
    `word_add ms (word 5424):int64`,`callerX29:int64`] (SPEC_ALL CLIENT_DH_ADAPTER_RFC7748_SOME_RETURN) in
  let g1,e=dest_imp(concl first) and g2,f=dest_imp(concl last) in
  let h,a=strip_comb e and _,b=strip_comb f in let s,p=dest_abs(el 1 a) and _,q=dest_abs(el 2 b) in
  let pre=mk_abs(s,mk_conj(p,`client_noise_snow_dalek_domain s`)) in
  let post=mk_abs(s,mk_conj(q,`read(memory :> bytes256(word_add ms (word 5345))) s=
      word(x25519_rfc7748_value raw peerkey) /\
    read(memory :> bytes256 state) s=ck /\ read(memory :> bytes256(word_add state (word 32))) s=prior /\
    read(memory :> bytes256(word_add ms (word 5136))) s=pub /\
    read(memory :> bytes256(word_add ms (word 5168))) s=noise_handshake_public_hash prior pub /\
    read(memory :> bytes64(word_add ms (word 5432))) s=lr`)) in
  let areas=`[(ms:int64,5488);(obj,64);(shaobj,105)]` in
  let layout=dalek_region_layout areas client_noise_snow_regions in
  let misc=`ALLPAIRS nonoverlapping [(ms:int64,5488);(obj,64);(shaobj,105)]
    [(word 0x3849a4,784);(word 0x513550,476);(word 0x22e340,32);(state,64)] /\
    nonoverlapping (ms,5488)(obj,64)` in
  let defs=[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;MODIFIABLE_GPRS;MODIFIABLE_SIMD_REGS;MODIFIABLE_UPPER_SIMD_REGS;SOME_FLAGS] in
  let coarse=`MAYCHANGE [SP;X18;X19;X20;X21;X22;X23;X29;X30] ,,
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [memory :> bytes(ms,5488);memory :> bytes(obj,64);memory :> bytes(shaobj,105)]` in
  let frame=list_mk_icomb ",," [coarse;el 3 b] in
  let goal=mk_imp(list_mk_conj[g1;g2;layout;misc],list_mk_comb(h,[hd a;pre;post;frame])) in
  let wider=prove(list_mk_icomb "subsumed" [el 3 a;coarse],REWRITE_TAC(defs @ [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SUBSUMED_MAYCHANGE_TAC) in
  let coarse_stable=SPEC_ALL(client_noise_snow_domain_stable coarse defs areas) in
  let images=map client_noise_snow_image_read [client_dh_adapter_mc;client_snow_set_mc;candidate_memcpy_mc;client_noise_writer_mc] in
  let rules=images @ defs @ [CLIENT_DH_RFC7748_RECLAMP;NOISE_DH_LANES;client_noise_writer_fixed_images;ALL;ALLPAIRS;C_ARGUMENTS;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE rules in
  let stage label th=MP_TAC(norm th) THEN ARM_BIGSTEP_TAC CLIENT_NOISE_WRITER_EXEC label THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  let guard=ASSUME(fst(dest_imp goal)) in let a1,gs=CONJ_PAIR guard in let a2,gs=CONJ_PAIR gs in let ro,extra=CONJ_PAIR gs in
  let prefix=MATCH_MP ENSURES_FRAME_SUBSUMED (CONJ wider (MP first a1)) in
  let carried=BETA_RULE(MATCH_MP ENSURES_FRAME_INVARIANT (CONJ (MP coarse_stable ro) prefix)) in
  GEN_ALL(prove(goal,DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC rules THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN MP_TAC(norm extra) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word 0x3849a4) client_noise_writer_mc` ASSUME_TAC THENL
      [ASM_REWRITE_TAC images THEN CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN stage "s1" carried THEN stage "s2" (MP last a2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
