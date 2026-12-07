(* The linked responder calls its public-key method, then calls SHA-256 twice
   with two 32-byte slices. The protocol name occupies two read-only literals. *)
let candidate_build_responder_mc = define_word_list "candidate_build_responder_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_BUILD_RESPONDER_BIN")));;
let CANDIDATE_BUILD_RESPONDER_EXEC = ARM_MK_EXEC_RULE candidate_build_responder_mc;;
let CANDIDATE_RESPONDER_NAME_HASH_CALL = prove
 (`!pc sp binding. pc=0xb080e0 /\ aligned 16 sp /\ nonoverlapping(sp,480)(word pc,668)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_build_responder_mc /\
         read PC s=word(pc+84) /\ read SP s=sp /\ read X29 s=word_add sp (word 480) /\
         read X22 s=word_add sp(word 64) /\ read X20 s=binding /\
         read(memory :> bytes128 (word 0x200400)) s=word 0x435f39313535325f4b4e5f6573696f4e /\
         read(memory :> bytes128 (word 0x2006a0)) s=word 0x3635324148535f796c6f506168436168)
    (\s. read PC s=word(pc+27516) /\ read X30 s=word(pc+136) /\ read SP s=sp /\
         C_ARGUMENTS [word_add sp (word 8);word_add sp (word 448);word 32;binding;word 32] s /\
         read X8 s=word_add sp (word 384) /\
         read(memory :> bytes256(word_add sp(word 320))) s=noise_nk_protocol_name /\
         read(memory :> bytes256(word_add sp(word 448))) s=noise_nk_protocol_name)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X9;X30] ,, MAYCHANGE [Q0;Q1] ,,
     MAYCHANGE [memory :> bytes(word_add sp(word 320),32);memory :> bytes(word_add sp(word 448),32)] ,,
     MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->let phys,geom=CONJ_PAIR h in
    MP_TAC geom THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;CONJUNCT1 READ_MEMORY_BYTESIZED_UNSPLIT;noise_nk_protocol_name] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC CANDIDATE_BUILD_RESPONDER_EXEC (1--2) THEN
    MAP_EVERY (fun reg ->
      SUBGOAL_THEN (mk_eq(list_mk_icomb "read"[reg;`s2:armstate`],`word 0x200000:int64`)) ASSUME_TAC THENL
      [ASM_REWRITE_TAC[] THEN REWRITE_TAC[phys] THEN CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV));
       DISCARD_ASSUMPTIONS_TAC (fun th->let t=concl th in is_eq t &&
        lhs t=list_mk_icomb "read"[reg;`s2:armstate`] && vfree_in `pc:num` t)])
    [`X8`;`X9`] THEN
    ARM_STEPS_TAC CANDIDATE_BUILD_RESPONDER_EXEC (3--13) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)) o
      REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN ASM_REWRITE_TAC[]));;

let CANDIDATE_RESPONDER_PUBLIC_HASH_CALL = prove
 (`!pc sp. ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_build_responder_mc /\
         read PC s=word(pc+136) /\ read SP s=sp /\ read X29 s=word_add sp (word 480))
    (\s. read PC s=word(pc+27516) /\ read X30 s=word(pc+168) /\ read SP s=sp /\
         read X8 s=word_add sp(word 352) /\ C_ARGUMENTS
         [word_add sp(word 8);word_add sp(word 384);word 32;word_add sp(word 288);word 32] s)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN
  ARM_SIM_TAC CANDIDATE_BUILD_RESPONDER_EXEC (1--8) THEN CONV_TAC NUM_REDUCE_CONV);;
