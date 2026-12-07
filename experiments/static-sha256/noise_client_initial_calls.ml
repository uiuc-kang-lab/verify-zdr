(* The selected client binary initializes the symmetric state in initiate,
   after generating an ephemeral private key. Its SHA adapter uses a vtable. *)
let candidate_client_initiate_mc = define_word_list "candidate_client_initiate_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_CLIENT_INITIATE_BIN")));;
let CANDIDATE_CLIENT_INITIATE_EXEC = ARM_MK_EXEC_RULE candidate_client_initiate_mc;;

let CANDIDATE_CLIENT_NAME_HASH_CALL = prove
 (`!pc sp state ephemeral. pc=0x384ee8 /\ aligned 16 sp /\ nonoverlapping(sp,912)(word pc,1128) /\
      nonoverlapping(sp,912)(word 0x2018a0,16)
   ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_client_initiate_mc /\
      read PC s=word(pc+284) /\ read SP s=sp /\ read X29 s=word_add sp(word 912) /\ read X19 s=state /\
      read(memory :> bytes256(word_add sp(word 449))) s=ephemeral /\
      read(memory :> bytes128(word 0x2013e0)) s=word 0x435f39313535325f4b4e5f6573696f4e /\
      read(memory :> bytes128(word 0x2018a0)) s=word 0x3635324148535f796c6f506168436168)
    (\s. read PC s=word 0x51372c /\ read SP s=sp /\ read X30 s=word(pc+360) /\
      read X8 s=word_add sp(word 880) /\
      C_ARGUMENTS [word_add sp(word 352);word_add sp(word 848);word 32;word_add state(word 376);word 32] s /\
      read(memory :> bytes256(word_add sp(word 416))) s=ephemeral /\
      read(memory :> bytes256(word_add sp(word 448))) s=noise_nk_protocol_name /\
      read(memory :> bytes256(word_add sp(word 848))) s=noise_nk_protocol_name)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X9;X22;X23;X24;X30] ,, MAYCHANGE [Q0;Q1;Q2] ,,
     MAYCHANGE [memory :> bytes(word_add sp(word 416),64);memory :> bytes(word_add sp(word 848),32)] ,,
     MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->let phys,layout=CONJ_PAIR h in MP_TAC layout THEN STRIP_TAC THEN
    REWRITE_TAC[C_ARGUMENTS;CONJUNCT1 READ_MEMORY_BYTESIZED_UNSPLIT;noise_nk_protocol_name;WORD_ADD_ASSOC_CONSTS] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)) THEN ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC CANDIDATE_CLIENT_INITIATE_EXEC (1--3) THEN
    MAP_EVERY(fun reg->
      SUBGOAL_THEN(mk_eq(list_mk_icomb "read"[reg;`s3:armstate`],`word 0x201000:int64`)) ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[phys] THEN CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV));
        DISCARD_ASSUMPTIONS_TAC(fun th->let t=concl th in is_eq t && lhs t=list_mk_icomb "read"[reg;`s3:armstate`] &&
          vfree_in `pc:num` t)]) [`X8`;`X9`] THEN
    ARM_STEPS_TAC CANDIDATE_CLIENT_INITIATE_EXEC (4--19) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)) o REWRITE_RULE[WORD_ADD_ASSOC_CONSTS]) THEN
    ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;phys] THEN CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV))));;

let CANDIDATE_CLIENT_PEER_HASH_CALL = prove
 (`!pc sp state. pc=0x384ee8 ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_client_initiate_mc /\ read PC s=word(pc+360) /\
      read SP s=sp /\ read X19 s=state /\ read X25 s=word_add sp(word 448) /\ read X29 s=word_add sp(word 912))
    (\s. read PC s=word 0x51372c /\ read SP s=sp /\ read X30 s=word(pc+388) /\ read X8 s=word_add sp(word 480) /\
      C_ARGUMENTS [word_add sp(word 352);word_add sp(word 880);word 32;word_add state(word 344);word 32] s)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X8;X30] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN DISCH_THEN(fun phys->REWRITE_TAC[C_ARGUMENTS] THEN
   ARM_SIM_TAC CANDIDATE_CLIENT_INITIATE_EXEC (1--7) THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;phys] THEN
   CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV))));;

let CANDIDATE_CLIENT_INITIAL_STATE_TO_WRITER = prove
 (`!pc sp state dst. pc=0x384ee8 /\ nonoverlapping(sp,912)(word pc,1128)
    ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_client_initiate_mc /\ read PC s=word(pc+388) /\
      read SP s=sp /\ read X19 s=state /\ read X21 s=dst /\ read X29 s=word_add sp(word 912))
    (\s. read PC s=word 0x3849a4 /\ read SP s=sp /\ read X30 s=word(pc+540) /\
      C_ARGUMENTS [word_add sp(word 352);word_add sp(word 448);word_add sp(word 416);word_add state(word 344);dst] s /\
      read(memory :> bytes256(word_add sp(word 880))) s=word 0)
    (MAYCHANGE [PC;X0;X1;X2;X3;X4;X30] ,, MAYCHANGE [memory :> bytes(word_add sp(word 880),32)] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN DISCH_THEN(fun h->let phys,layout=CONJ_PAIR h in ASSUME_TAC layout THEN REWRITE_TAC[C_ARGUMENTS] THEN
   ARM_SIM_TAC CANDIDATE_CLIENT_INITIATE_EXEC (1--38) THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS;phys] THEN
   CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)) THEN
   CONV_TAC(READ_MEMORY_SPLIT_CONV 5) THEN ASM_REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN
   CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV))));;
