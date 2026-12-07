(* At the HKDF handoff, the caller copies its 32-byte chaining key into the
   spills and preserved registers later consumed by the post-hash commit. *)
let NOISE_READER_SAVED_CK_EXEC =
  cipher_caller_exec cipher_read_handshake_mc "noise_reader_saved_ck_mc" 460 384;;

let CANDIDATE_NOISE_READER_KEY_HANDOFF_PRECISE =
  let body=concl(SPEC_ALL CANDIDATE_NOISE_READER_KEY_HANDOFF) in
  let geom,ens=dest_imp body in let h,a=strip_comb ens in
  let s,b=dest_abs(el 1 a) and _,p=dest_abs(el 2 a) in
  let before=mk_conj(subst[`word(pc+460):int64`,`word(pc+472):int64`] b,
       vsubst[s,`s:armstate`] `read (memory :> bytes256(word_add sp (word 352))) s = ck`) in
  let after=mk_conj(p,vsubst[s,`s:armstate`] `noise_reader_saved_ck ck sp s /\ read X23 s = obj /\ read X28 s = word 0xb41e90`) in
  let narrow=`MAYCHANGE [memory :> bytes(word_add sp (word 12),116);memory :> bytes(word_add sp (word 228),121);
      memory :> bytes(word_add sp (word 460),1);memory :> bytes(word_add sp (word 496),32);memory :> bytes(obj,32)]` in
  let broad=`MAYCHANGE [memory :> bytes(sp,560);memory :> bytes(obj,32)]` in
  let frame=subst[narrow,broad](el 3 a) in
  let g=mk_imp(geom,list_mk_comb(h,[hd a;mk_abs(s,before);mk_abs(s,after);frame])) in
  GEN_ALL(prove(g,REWRITE_TAC[ALLPAIRS;ALL;C_ARGUMENTS;NATIVE_CIPHER_SET_IMAGE;noise_reader_saved_ck] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun t -> if can (term_match [] `read (memory :> bytes256(word_add sp (word 352))) s0 = (ck:256 word)`) (concl t)
      then STRIP_ASSUME_TAC(CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
        (REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] (CONV_RULE (READ_MEMORY_SPLIT_CONV 5) t))) else failwith "initial CK") THEN
    ARM_STEPS_TAC NOISE_READER_SAVED_CK_EXEC (1--85) THEN
    MP_TAC(SPECL [`0xb41e90`;`obj:int64`;`word_add sp (word 496):int64`;`lo:int128`;`hi:int128`;
                  `word(pc+800):int64`] CANDIDATE_NOISE_CIPHER_SET) THEN
    ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN REWRITE_TAC[NATIVE_CIPHER_SET_IMAGE] THEN
    ARM_BIGSTEP_TAC NOISE_READER_SAVED_CK_EXEC "s86" THEN TRY(ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;ARITH] THEN NO_TAC) THEN
    ARM_STEPS_TAC NOISE_READER_SAVED_CK_EXEC (87--97) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN (CONV_TAC WORD_BLAST ORELSE CONV_TAC WORD_RULE)));;

(* The exact stores leave the adjacent 32-byte peer and transcript snapshots
   available for the public cipher and later state commit. *)
let CANDIDATE_NOISE_READER_KEY_HANDOFF_SAVED =
  let th=SPEC_ALL CANDIDATE_NOISE_READER_KEY_HANDOFF_PRECISE in
  let geom,ens=dest_imp(concl th) in let h,a=strip_comb ens in
  let frame=el 3(snd(strip_comb (snd(dest_imp(concl(SPEC_ALL CANDIDATE_NOISE_READER_KEY_HANDOFF)))))) in
  GEN_ALL(prove(mk_imp(geom,list_mk_comb(h,[hd a;el 1 a;el 2 a;frame])),DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC(el 3 a) THEN CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC;MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]]));;

let CANDIDATE_NOISE_READER_KEY_HANDOFF_INPUTS =
  let th=SPEC_ALL CANDIDATE_NOISE_READER_KEY_HANDOFF_PRECISE in
  let geom,ens=dest_imp(concl th) in let h,a=strip_comb ens in
  let remember pred=let s,b=dest_abs pred in
    mk_abs(s,mk_conj(b,vsubst[s,`s:armstate`] `read (memory :> bytes256(word_add sp (word 128))) s=peer /\
                                     read (memory :> bytes256(word_add sp (word 160))) s=ad`)) in
  let goal=mk_imp(geom,list_mk_comb(h,[hd a;remember(el 1 a);remember(el 2 a);el 3 a])) in
  GEN_ALL(prove(goal,REWRITE_TAC[ALLPAIRS;ALL;C_ARGUMENTS;NATIVE_CIPHER_SET_IMAGE] THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN MP_TAC(REWRITE_RULE[ALLPAIRS;ALL;C_ARGUMENTS;NATIVE_CIPHER_SET_IMAGE] th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN ARM_BIGSTEP_TAC NOISE_READER_SAVED_CK_EXEC "s1" THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]));;
