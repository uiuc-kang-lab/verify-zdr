(* The five discarded bits select one raw seed in each fiber of the linked
   clamp. Number them from the three low bits to the two high bits. *)
let dalek_seed_index = new_definition
 `dalek_seed_index (raw:int256) :5 word =
    word_or (word_subword raw (0,3)) (word_shl (word_subword raw (254,2)) 3)`;;
let dalek_restore_seed = new_definition
 `dalek_restore_seed (clamped:int256) (discarded:5 word) =
    word_or (word_and clamped (word(2 EXP 254 - 8)))
     (word_or (word_subword discarded (0,3)) (word_shl (word_subword discarded (3,2)) 254))`;;
let DALEK_SEED_INVERSES = prove
 (`(!raw. dalek_restore_seed (dalek_clamped_scalar raw) (dalek_seed_index raw) = raw) /\
   (!c i. dalek_seed_index (dalek_restore_seed c i) = i) /\
   (!c i. dalek_clamped_scalar (dalek_restore_seed c i) = dalek_clamped_scalar c)`,
  REWRITE_TAC[dalek_seed_index;dalek_restore_seed;dalek_clamped_scalar] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN CONV_TAC WORD_BLAST);;

let DALEK_CLAMP_PREIMAGES = prove
 (`!c. dalek_clamped_scalar c = c ==> {r | dalek_clamped_scalar r = c} HAS_SIZE 32`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN
    `{r | dalek_clamped_scalar r = c} =
      IMAGE (\n:num. dalek_restore_seed c (word n)) {n | n < 32}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `r:int256` THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `val(dalek_seed_index r)` THEN REWRITE_TAC[WORD_VAL] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[DALEK_SEED_INVERSES];
        MP_TAC(SPEC `dalek_seed_index r` (INST_TYPE [`:5`,`:N`] VAL_BOUND)) THEN
        CONV_TAC (DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[DALEK_SEED_INVERSES]];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN REWRITE_TAC[HAS_SIZE_NUMSEG_LT;IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o AP_TERM `val:(5 word)->num` o AP_TERM `dalek_seed_index` o check (is_eq o concl)) THEN
    REWRITE_TAC[DALEK_SEED_INVERSES;VAL_WORD] THEN CONV_TAC (DEPTH_CONV DIMINDEX_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT]]);;

(* The destination here is the 32-byte argument at the linked multiply entry. *)
let CANDIDATE_DALEK_CLAMP_32_TO_1 = prove
 (`!pc sp seed peer output (raw:int256).
    aligned 16 sp /\ nonoverlapping (sp,48) (word pc,68) /\
    nonoverlapping (seed,32) (word pc,68) /\ nonoverlapping (sp,48) (seed,32)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_clamp_mc /\
           read PC s = word pc /\ read SP s = word_add sp (word 48) /\
           read X0 s = peer /\ read X1 s = seed /\ read X8 s = output /\
           read (memory :> bytes256 seed) s = raw)
      (\s. read PC s = word(pc+3232) /\ read X1 s = sp /\
           read (memory :> bytes256 sp) s = dalek_clamped_scalar raw /\
           {r | dalek_clamped_scalar r = read (memory :> bytes256 sp) s} HAS_SIZE 32)
      (MAYCHANGE [PC;SP;X1;X9;X10;X11;X29;X30] ,, MAYCHANGE [Q0;Q1] ,,
       MAYCHANGE [memory :> bytes(sp,48);memory :> bytes(seed,32)] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `\s:armstate. read PC s = word(pc+3232) /\ read X30 s = word(pc+56) /\
           read SP s = sp /\ read X0 s = peer /\ read X1 s = sp /\ read X8 s = output /\
           read (memory :> bytes256 sp) s = dalek_clamped_scalar raw` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DALEK_CLAMP_PREIMAGES THEN
    REWRITE_TAC[dalek_clamped_scalar] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_BLAST;
    MATCH_MP_TAC CANDIDATE_DALEK_CLAMP_CALL THEN ASM_REWRITE_TAC[]]);;
