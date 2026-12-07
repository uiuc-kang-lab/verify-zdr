(* Snow writes the exact result to its caller, zeroizes its own Montgomery
   temporary, returns Ok (including a zero result), and restores its ABI. *)
let noise_snow_saved = new_definition
 `noise_snow_saved sp fp lr r19 r20 s <=>
    read (memory :> bytes64(word_add sp (word 96))) s=fp /\
    read (memory :> bytes64(word_add sp (word 104))) s=lr /\
    read (memory :> bytes64(word_add sp (word 112))) s=r20 /\
    read (memory :> bytes64(word_add sp (word 120))) s=r19`;;
let noise_snow_tail_layout = new_definition
 `noise_snow_tail_layout pc zpc sp out <=>
    aligned 16 sp /\ nonoverlapping (sp,128) (out,32) /\
    ALLPAIRS nonoverlapping [(sp,128);(out,32)] [(word pc,156);(word zpc,132)]`;;
let noise_snow_image_read mc =
  let size=CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` mc) in
  REWRITE_RULE[size](ISPECL [`s:armstate`;`p:int64`;lhs(concl mc)] DALEK_CODE_AS_MEMORY);;
let NOISE_SNOW_COPY_LIVE = prove
 (`!pc zpc sp out x fp lr r19 r20. noise_snow_tail_layout pc zpc sp out ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_snow_dh_mc /\ aligned_bytes_loaded s (word zpc) candidate_mont_zeroize_mc /\
         read PC s=word(pc+64) /\ read SP s=sp /\ read X19 s=word 32 /\ read X20 s=out /\
         noise_dh_lanes sp x s /\ noise_snow_saved sp fp lr r19 r20 s)
    (\s. aligned_bytes_loaded s (word pc) candidate_snow_dh_mc /\ aligned_bytes_loaded s (word zpc) candidate_mont_zeroize_mc /\
         read PC s=word(pc+17256) /\ read X30 s=word(pc+88) /\ read SP s=sp /\ read X0 s=sp /\
         noise_dh_lanes out x s /\ noise_snow_saved sp fp lr r19 r20 s)
    (MAYCHANGE [PC;X0;X30] ,, MAYCHANGE [Q0;Q1] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes(out,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[noise_snow_tail_layout;ALL;ALLPAIRS;noise_snow_saved;noise_dh_lanes;SOME_FLAGS;noise_snow_image_read candidate_mont_zeroize_mc] THEN
  STRIP_TAC THEN ARM_SIM_TAC CANDIDATE_SNOW_DH_EXEC (1--6));;
let NOISE_SNOW_ZERO_LIVE = prove
 (`!pc zpc sp out x fp lr r19 r20. noise_snow_tail_layout pc zpc sp out ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_snow_dh_mc /\ aligned_bytes_loaded s (word zpc) candidate_mont_zeroize_mc /\
         read PC s=word zpc /\ read X30 s=word(pc+88) /\ read SP s=sp /\ read X0 s=sp /\
         noise_dh_lanes out x s /\ noise_snow_saved sp fp lr r19 r20 s)
    (\s. aligned_bytes_loaded s (word pc) candidate_snow_dh_mc /\ read PC s=word(pc+88) /\ read SP s=sp /\
         noise_dh_lanes out x s /\ noise_snow_saved sp fp lr r19 r20 s /\
         !i. i<32 ==> read (memory :> bytes8(word_add sp (word i))) s=word 0)
    (MAYCHANGE [PC] ,, MAYCHANGE [memory :> bytes(sp,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[noise_snow_tail_layout;ALL;ALLPAIRS;noise_snow_saved;noise_dh_lanes;noise_snow_image_read candidate_snow_dh_mc] THEN
  STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
  ARM_SIM_TAC CANDIDATE_MONT_ZEROIZE_EXEC (1--33));;
let NOISE_SNOW_RET_LIVE = prove
 (`!pc sp out x fp lr r19 r20. aligned 16 sp ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_snow_dh_mc /\ read PC s=word(pc+88) /\ read SP s=sp /\
         noise_dh_lanes out x s /\ noise_snow_saved sp fp lr r19 r20 s /\
         !i. i<32 ==> read (memory :> bytes8(word_add sp (word i))) s=word 0)
    (\s. read PC s=lr /\ read SP s=word_add sp (word 128) /\ read X0 s=word 255 /\
         read X19 s=r19 /\ read X20 s=r20 /\ read X29 s=fp /\ read X30 s=lr /\
         noise_dh_lanes out x s /\ !i. i<32 ==> read (memory :> bytes8(word_add sp (word i))) s=word 0)
    (MAYCHANGE [PC;SP;X0;X19;X20;X29;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[noise_snow_saved;noise_dh_lanes] THEN
  ARM_SIM_TAC CANDIDATE_SNOW_DH_EXEC (1--5));;
let CANDIDATE_SNOW_DH_COMPLETE_RETURN =
  let image=[`pc+17256`,`zpc:num`] in
  let copy=INST image (SPEC_ALL NOISE_SNOW_COPY_LIVE) and wipe=INST image (SPEC_ALL NOISE_SNOW_ZERO_LIVE) in
  let guard=fst(dest_imp(concl copy)) in let g=ASSUME guard in
  let aligned=CONJUNCT1(REWRITE_RULE[noise_snow_tail_layout] g) in
  let ret=MP (SPEC_ALL NOISE_SNOW_RET_LIVE) aligned in
  GEN_ALL(DISCH guard (MATCH_MP ENSURES_TRANS (CONJ (MP copy g) (MATCH_MP ENSURES_TRANS (CONJ (MP wipe g) ret)))));;
