(* Linked mul_clamped through the call to Montgomery multiplication. The wrapper
   first changes the two endpoint bytes in place and then copies both halves
   to its stack. The callee receives the stack address in X1. *)
let candidate_dalek_clamp_mc = define_word_list "candidate_dalek_clamp_mc"
  (term_of_bytes (load_file (Sys.getenv "ZDR_CAND_DALEK_CLAMP_BIN")));;
let CANDIDATE_DALEK_CLAMP_EXEC = ARM_MK_EXEC_RULE candidate_dalek_clamp_mc;;
let dalek_clamped_scalar = new_definition
 `dalek_clamped_scalar (raw:int256) =
    word_or (word_and raw (word(2 EXP 254 - 8))) (word(2 EXP 254))`;;
let CANDIDATE_DALEK_CLAMP_CALL = prove
 (`!pc sp seed peer output (raw:int256).
    aligned 16 sp /\ nonoverlapping (sp,48) (word pc,68) /\
    nonoverlapping (seed,32) (word pc,68) /\ nonoverlapping (sp,48) (seed,32)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_clamp_mc /\
           read PC s = word pc /\ read SP s = word_add sp (word 48) /\
           read X0 s = peer /\ read X1 s = seed /\ read X8 s = output /\
           read (memory :> bytes256 seed) s = raw)
      (\s. read PC s = word(pc+3232) /\ read X30 s = word(pc+56) /\
           read SP s = sp /\ read X0 s = peer /\ read X1 s = sp /\ read X8 s = output /\
           read (memory :> bytes256 sp) s = dalek_clamped_scalar raw)
      (MAYCHANGE [PC;SP;X1;X9;X10;X11;X29;X30] ,, MAYCHANGE [Q0;Q1] ,,
       MAYCHANGE [memory :> bytes(sp,48);memory :> bytes(seed,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY MEMORY_SPLIT_TAC (0--4) THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_CLAMP_EXEC (1--10) THEN
  MAP_EVERY (fun tm -> MP_TAC(READ_MEMORY_MERGE_CONV 4 tm) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
    [`read (memory :> bytes128 seed) s10`;
     `read (memory :> bytes128(word_add seed (word 16))) s10`] THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_CLAMP_EXEC (11--14) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[CONJUNCT1 READ_MEMORY_BYTESIZED_SPLIT;dalek_clamped_scalar] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_BLAST);;

(* The same linked call reaches the decoder with both input interpretations in
   scope, including after the decoder has written its disjoint ladder frame. *)
let CANDIDATE_DALEK_INPUTS =
  let code = [CONJ (fst CANDIDATE_DALEK_CLAMP_EXEC) TRUTH;
              CONJ (CONV_RULE (RAND_CONV LENGTH_CONV)
                  (AP_TERM `LENGTH:(byte list)->num` candidate_dalek_mul_mc)) TRUTH] in
  let use th = MP_TAC th THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; ARM_ENSURES_SUBSUBLEMMA_TAC code "s0" "s1" THEN ASM_REWRITE_TAC[]] in
  prove
   (`!pc sp frame seed peer output (raw:int256) (u:int256).
      aligned 16 sp /\ aligned 16 frame /\ word_add frame (word 352) = sp /\
      nonoverlapping (sp,48) (frame,352) /\
      ALLPAIRS nonoverlapping [(sp,48);(frame,352);(seed,32)]
          [(word pc,68);(word(pc+3232),716);(peer,32)] /\
      nonoverlapping (sp,48) (seed,32)
      ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_dalek_clamp_mc /\
            read PC s = word pc /\
            aligned_bytes_loaded s (word(pc+3232)) candidate_dalek_mul_mc /\
            read SP s = word_add sp (word 48) /\
            read X0 s = peer /\ read X1 s = seed /\ read X8 s = output /\
            read (memory :> bytes256 seed) s = raw /\ read (memory :> bytes(peer,32)) s = val (u:int256))
       (\s. read PC s = word(pc+3372) /\ read SP s = frame /\ read X1 s = sp /\
            read (memory :> bytes256 sp) s = dalek_clamped_scalar raw /\
            dalek_peer_number frame s = val (u:int256) MOD 2 EXP 255 /\
            dalek_peer_number frame s MOD (2 EXP 255 - 19) =
            (val u MOD 2 EXP 255) MOD (2 EXP 255 - 19))
       (MAYCHANGE [PC;SP;X0;X1;X8;X9;X10;X11;X12;X20;X21;X22;X29;X30] ,,
        MAYCHANGE [Q0;Q1] ,, MAYCHANGE [memory :> bytes(sp,48);memory :> bytes(frame,352);
                                        memory :> bytes(seed,32)] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
    ENSURES_SEQUENCE_TAC `pc+3232`
      `\s. aligned_bytes_loaded s (word(pc+3232)) candidate_dalek_mul_mc /\
           read SP s = sp /\ read X0 s = peer /\ read X1 s = sp /\
           read (memory :> bytes256 sp) s = dalek_clamped_scalar raw /\
           read (memory :> bytes(peer,32)) s = val (u:int256)` THEN
    CONJ_TAC THENL
     [use (SPECL [`pc:num`;`sp:int64`;`seed:int64`;`peer:int64`;`output:int64`;`raw:int256`]
                 CANDIDATE_DALEK_CLAMP_CALL);
      use (REWRITE_RULE[ARITH_RULE `(pc+3232)+140 = pc+3372`]
             (SPECL [`pc+3232`;`frame:int64`;`peer:int64`;`u:int256`] CANDIDATE_DALEK_PEER_RED))]);;
