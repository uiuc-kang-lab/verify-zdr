(* The ARM model prepends events. Keep the data-load events, including the
   size of each load, so addresses read during cleanup can be stated exactly. *)
let candidate_cleanup_loads = new_definition
 `candidate_cleanup_loads (e:uarch_event list) =
    FILTER (\ev. ?p:int64#num. ev = EventLoad p) e`;;

let CANDIDATE_CLEANUP_LOADS_CLAUSES = prove
 (`(!p e. candidate_cleanup_loads (CONS (EventLoad p) e) =
            CONS (EventLoad p) (candidate_cleanup_loads e)) /\
   (!p e. candidate_cleanup_loads (CONS (EventStore p) e) = candidate_cleanup_loads e) /\
   (!p e. candidate_cleanup_loads (CONS (EventJump p) e) = candidate_cleanup_loads e)`,
  REWRITE_TAC[candidate_cleanup_loads;FILTER;distinctness "address_uarch_event"] THEN
  MESON_TAC[]);;

let CANDIDATE_HMAC_DIGEST_SCRUB_LOADS = prove
 (`!pc sp lr e. aligned 16 sp /\ nonoverlapping (word pc,284) (sp,192)
    ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) candidate_hmac_mc /\
             read PC s = word(pc+140) /\ read SP s = sp /\
             read X29 s = word_add sp (word 160) /\
             read (memory :> bytes64(word_add sp (word 168))) s = lr /\
             candidate_cleanup_loads (read events s) = e)
        (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
             read (memory :> bytes256(word_add sp (word 128))) s = word 0 /\
             candidate_cleanup_loads (read events s) =
               CONS (EventLoad (word_add sp (word 160),16))
                 (CONS (EventLoad (word_add sp (word 176),16)) e))
        (MAYCHANGE [PC;SP;X19;X20;X29;X30] ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(word_add sp (word 128),32)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `old:uarch_event list` `read events:armstate->uarch_event list` THEN
  ARM_SIM_TAC CANDIDATE_HMAC_EXEC (1--36) THEN
  ASM_REWRITE_TAC[CANDIDATE_CLEANUP_LOADS_CLAUSES] THEN
  CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_HASH_DIGEST_SCRUB_LOADS = prove
 (`!pc sp lr e. aligned 16 sp /\ nonoverlapping (word pc,272) (sp,96)
    ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) candidate_hash_mc /\
             read PC s = word(pc+120) /\ read SP s = sp /\
             read (memory :> bytes64(word_add sp (word 40))) s = lr /\
             candidate_cleanup_loads (read events s) = e)
        (\s. read PC s = lr /\ read SP s = word_add sp (word 96) /\
             read (memory :> bytes256 sp) s = word 0 /\
             candidate_cleanup_loads (read events s) =
               CONS (EventLoad (word_add sp (word 32),16))
                (CONS (EventLoad (word_add sp (word 48),16))
                  (CONS (EventLoad (word_add sp (word 64),16))
                    (CONS (EventLoad (word_add sp (word 80),16)) e))))
        (MAYCHANGE [PC;SP;X19;X20;X21;X22;X23;X24;X29;X30] ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(sp,32)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `old:uarch_event list` `read events:armstate->uarch_event list` THEN
  ARM_SIM_TAC CANDIDATE_HASH_EXEC (1--38) THEN
  ASM_REWRITE_TAC[CANDIDATE_CLEANUP_LOADS_CLAUSES] THEN
  CONV_TAC (READ_MEMORY_SPLIT_CONV 5) THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* Preserve the load history and the caller's code/stack/register facts across
   the native 64-byte helper. Its stores stay inside the designated pad. *)
let CANDIDATE_CLEAR_PAD_LOADS = prove
 (`!pc z lr e. val z + 64 < 2 EXP 64 /\ nonoverlapping (word pc,24) (z,64)
    ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) clear_bytes_mc /\
            read PC s = word pc /\ C_ARGUMENTS [z;word 64] s /\
            read X30 s = lr /\ candidate_cleanup_loads (read events s) = e)
       (\s. read PC s = lr /\ read (memory :> bytes(z,64)) s = 0 /\
            candidate_cleanup_loads (read events s) = e)
       (MAYCHANGE [PC;X0;X1] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(z,64)])`,
  let sim ns = GHOST_INTRO_TAC `old:uarch_event list` `read events:armstate->uarch_event list` THEN
               ARM_SIM_TAC CLEAR_BYTES_EXEC ns THEN
               ASM_REWRITE_TAC[CANDIDATE_CLEANUP_LOADS_CLAUSES] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;SOME_FLAGS] THEN
  ENSURES_WHILE_UP_TAC `64` `pc+4` `pc+16`
    `\i s. read X0 s = word_add z (word i) /\ read X1 s = word(64-i) /\
           read X30 s = lr /\ read (memory :> bytes(z,i)) s = 0 /\
           candidate_cleanup_loads (read events s) = e /\
           (i = 0 \/ (read ZF s <=> i = 64))` THEN
  REWRITE_TAC[ARITH_RULE `~(64 = 0)`] THEN REPEAT CONJ_TAC THENL
   [sim [1] THEN ASM_REWRITE_TAC[WORD_ADD_0;SUB_0;READ_MEMORY_BYTES_TRIVIAL];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN VAL_INT64_TAC `64-i:num` THEN
    REWRITE_TAC[CLEAR_BYTES_PREFIX_STEP] THEN sim (1--3) THEN
    ASM_REWRITE_TAC[VAL_WORD_0;MULT_CLAUSES;ADD_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC WORD_RULE;
      IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL [AP_TERM_TAC THEN ARITH_TAC; ASM_ARITH_TAC];
      ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_1] THEN ASM_ARITH_TAC];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN sim [1];
    ASM_REWRITE_TAC[] THEN sim [1;2]]);;

(* The two direct BL instructions differ in their pad argument and return PC.
   Count loads from before each BL, including both its argument setup and RET. *)
let candidate_hmac_wipe_loads outer =
  let num = mk_small_numeral in
  let pad = if outer then `word_add (sp:int64) (word 64)` else `sp:int64` in
  let inst = vsubst [pad,`z:int64`; num (if outer then 128 else 116),`entry:num`;
                     num (if outer then 140 else 128),`resume:num`] in
  prove(list_mk_forall ([`pc:num`;`sp:int64`;`e:uarch_event list`],inst
    `val z + 64 < 2 EXP 64 /\ nonoverlapping (word(pc+237872),24) (z,64)
     ==> ensures arm
        (\s. aligned_bytes_loaded s (word(pc+237872)) clear_bytes_mc /\
             read PC s = word(pc+entry) /\
             aligned_bytes_loaded s (word pc) candidate_hmac_mc /\ read SP s = sp /\
             candidate_cleanup_loads (read events s) = e)
        (\s. read PC s = word(pc+resume) /\ read (memory :> bytes(z,64)) s = 0 /\
             candidate_cleanup_loads (read events s) = e)
        (MAYCHANGE [PC;X0;X1;X30] ,, MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(z,64)])`),
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
    ENSURES_SEQUENCE_TAC `pc+237872` (inst
       `\s. C_ARGUMENTS [z;word 64] s /\ read X30 s = word(pc+resume) /\
            candidate_cleanup_loads (read events s) = e`) THEN
    CONJ_TAC THENL
     [GHOST_INTRO_TAC `old:uarch_event list` `read events:armstate->uarch_event list` THEN
      REWRITE_TAC(C_ARGUMENTS::(!simulation_precanon_thms)) THEN ENSURES_INIT_TAC "s0" THEN
      MAP_EVERY (fun s -> ARM_VERBOSE_SUBSTEP_TAC CANDIDATE_HMAC_EXEC
        [CONJ (fst CLEAR_BYTES_EXEC) TRUTH] s THEN DISCARD_OLDSTATE_TAC s) ["s1";"s2";"s3"] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CANDIDATE_CLEANUP_LOADS_CLAUSES] THEN
      CONV_TAC WORD_RULE;
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC (inst
        `MAYCHANGE [PC;X0;X1] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(z,64)]`) THEN REWRITE_TAC[SOME_FLAGS] THEN
      CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`pc+237872`;pad;inst `word(pc+resume):int64`;`e:uarch_event list`]
        CANDIDATE_CLEAR_PAD_LOADS) THEN ASM_REWRITE_TAC[SOME_FLAGS]]);;

let CANDIDATE_HMAC_INNER_WIPE_LOADS = candidate_hmac_wipe_loads false;;
let CANDIDATE_HMAC_OUTER_WIPE_LOADS = candidate_hmac_wipe_loads true;;

(* Start immediately after the second hash returns. Neither pad nor the inner
   digest is read anywhere in this suffix, including during the wipes. *)
let CANDIDATE_HMAC_POSTHASH_CLEANUP_LOADS =
  let use th =
    MP_TAC(REWRITE_RULE[SOME_FLAGS] th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC
      (map (fun ex -> CONJ (fst ex) TRUTH) [CANDIDATE_HMAC_EXEC;CLEAR_BYTES_EXEC])
      "s0" "s1" THEN ASM_REWRITE_TAC[] in
  prove
   (`!pc sp lr e.
     aligned 16 sp /\ val sp + 192 < 2 EXP 64 /\
     nonoverlapping (word pc,284) (sp,192) /\
     nonoverlapping (word(pc+237872),24) (sp,192)
     ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc) candidate_hmac_mc /\
            read PC s = word(pc+116) /\
            aligned_bytes_loaded s (word(pc+237872)) clear_bytes_mc /\
            read SP s = sp /\ read X29 s = word_add sp (word 160) /\
            read (memory :> bytes64(word_add sp (word 168))) s = lr /\
            candidate_cleanup_loads (read events s) = e)
       (\s. read PC s = lr /\ read SP s = word_add sp (word 192) /\
            read (memory :> bytes(sp,64)) s = 0 /\
            read (memory :> bytes(word_add sp (word 64),64)) s = 0 /\
            read (memory :> bytes256(word_add sp (word 128))) s = word 0 /\
            candidate_cleanup_loads (read events s) =
              CONS (EventLoad (word_add sp (word 160),16))
                (CONS (EventLoad (word_add sp (word 176),16)) e))
       (MAYCHANGE [PC;SP;X0;X1;X19;X20;X29;X30] ,, MAYCHANGE SOME_FLAGS ,,
        MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,160)])`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
    ENSURES_SEQUENCE_TAC `pc+128`
     `\s. aligned_bytes_loaded s (word(pc+237872)) clear_bytes_mc /\ read SP s = sp /\
          read X29 s = word_add sp (word 160) /\
          read (memory :> bytes64(word_add sp (word 168))) s = lr /\
          read (memory :> bytes(sp,64)) s = 0 /\ candidate_cleanup_loads (read events s) = e` THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`pc:num`;`sp:int64`;`e:uarch_event list`] CANDIDATE_HMAC_INNER_WIPE_LOADS) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN (ASM_ARITH_TAC ORELSE NONOVERLAPPING_TAC);
                      DISCH_THEN use]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc+140`
     `\s. read SP s = sp /\ read X29 s = word_add sp (word 160) /\
          read (memory :> bytes64(word_add sp (word 168))) s = lr /\
          read (memory :> bytes(sp,64)) s = 0 /\
          read (memory :> bytes(word_add sp (word 64),64)) s = 0 /\
          candidate_cleanup_loads (read events s) = e` THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`pc:num`;`sp:int64`;`e:uarch_event list`] CANDIDATE_HMAC_OUTER_WIPE_LOADS) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
        REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
        DISCH_THEN use];
      MP_TAC(SPECL [`pc:num`;`sp:int64`;`lr:int64`;`e:uarch_event list`]
        CANDIDATE_HMAC_DIGEST_SCRUB_LOADS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN use]);;
