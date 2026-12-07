(* The terminal vector select receives a zero mask for every clamped seed.
   Stop before the late vectorized selection and affine arithmetic. *)
let _,candidate_dalek_mask_mc,CANDIDATE_DALEK_MASK_EXEC =
  let n = CONV_RULE(RAND_CONV LENGTH_CONV)(AP_TERM `LENGTH:byte list->num` candidate_dalek_mul_mc) in
  mk_sublist_of_mc "candidate_dalek_mask_mc" candidate_dalek_mul_mc (`0`,`596`) n;;
let DALEK_MASK_LOADED = REWRITE_RULE[ADD_CLAUSES]
  (ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_dalek_mul_mc candidate_dalek_mask_mc 0);;

let CANDIDATE_DALEK_FINAL_ZERO_MASK = prove
 (`!pc sp. aligned 16 sp ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+580) /\
         read SP s = sp /\ read X0 s = word 0)
    (\s. read PC s = word(pc+596) /\ read SP s = sp /\ read X8 s = word 0 /\
         read Q2 s = read (memory :> bytes128(word_add sp (word 48))) s /\
         read Q3 s = read (memory :> bytes128(word_add sp (word 64))) s /\
         read Q1 s = read (memory :> bytes128(word_add sp (word 128))) s)
    (MAYCHANGE [PC;X8] ,, MAYCHANGE [Q1;Q2;Q3] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DALEK_MASK_LOADED) THEN
  MAP_EVERY ABBREV_TAC [`v2 = read (memory :> bytes128(word_add sp (word 48))) s0`;
     `v3 = read (memory :> bytes128(word_add sp (word 64))) s0`;
     `v1 = read (memory :> bytes128(word_add sp (word 128))) s0`] THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_MASK_EXEC (1--4) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let CANDIDATE_DALEK_CLAMPED_EXIT =
  let loaded = [CONJ(CONV_RULE (RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:byte list->num` candidate_dalek_mul_mc)) TRUTH; CONJ(fst CANDIDATE_DALEK_BLACK_BOX_EXEC) TRUTH] in
  let use th = MP_TAC(REWRITE_RULE[SOME_FLAGS;BITVAL_CLAUSES;WORD_ZX_0] th) THEN
    ARM_ENSURES_SUBSUBLEMMA_TAC loaded "s0" "s1" THEN ASM_REWRITE_TAC[WORD_ZX_0] in
  let live extra = mk_abs(`s:armstate`,list_mk_conj
   ([`aligned_bytes_loaded s (word(pc+880)) candidate_dalek_black_box_mc`;`read SP s = sp`] @ extra)) in
  let join pc extra = ENSURES_SEQUENCE_TAC pc (live extra) THEN CONJ_TAC in
  prove(`!pc bb sp (seed:int256).
    aligned 16 sp /\ aligned 16 bb /\ word_add bb (word 16) = sp /\
    nonoverlapping (bb,16) (word pc,716) /\ nonoverlapping (bb,16) (word(pc+880),20)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) candidate_dalek_mul_mc /\ read PC s = word(pc+520) /\
          aligned_bytes_loaded s (word(pc+880)) candidate_dalek_black_box_mc /\ read SP s = sp /\
          read X20 s = word 0 /\ read X23 s = word(bitval(bit 0 (dalek_clamped_scalar seed))) /\
          read X29 s = word_add sp (word 256) /\ read (memory :> bytes64(word_add sp (word 216))) s = word 0 /\
          read (memory :> bytes64(word_add sp (word 224))) s = word 0)
     (\s. read PC s = word(pc+596) /\ read SP s = sp /\ read X8 s = word 0 /\
          read Q2 s = read (memory :> bytes128(word_add sp (word 48))) s /\
          read Q3 s = read (memory :> bytes128(word_add sp (word 64))) s /\
          read Q1 s = read (memory :> bytes128(word_add sp (word 128))) s)
     (MAYCHANGE [PC;SP;X0;X8;X10;X30] ,, MAYCHANGE [Q1;Q2;Q3] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(bb,16)] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS;DALEK_CLAMPED_ENDPOINTS;BITVAL_CLAUSES] THEN
   join `pc+196` [`read X29 s = word_add sp (word 256)`;`read (memory :> bytes64(word_add sp (word 216))) s = word 0`;
                   `read (memory :> bytes64(word_add sp (word 224))) s = word 0`;`read X0 s = word 0`] THENL
    [use(SPECL [`pc:num`;`F`] CANDIDATE_DALEK_LADDER_BACKEDGE);ALL_TAC] THEN
   join `pc+880` [`read X0 s = word 0`;`read X30 s = word(pc+580)`] THENL
    [use(SPECL [`pc:num`;`sp:int64`;`F`] CANDIDATE_DALEK_LADDER_EXHAUSTED);ALL_TAC] THEN
   join `pc+580` [`read X0 s = word 0`] THENL
    [MP_TAC(SPECL [`pc+880`;`bb:int64`;`word(pc+580):int64`;`word 0:byte`] CANDIDATE_DALEK_CHOICE_ID) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN use];ALL_TAC] THEN
   MP_TAC(SPECL [`pc:num`;`sp:int64`] CANDIDATE_DALEK_FINAL_ZERO_MASK) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN use]);;
