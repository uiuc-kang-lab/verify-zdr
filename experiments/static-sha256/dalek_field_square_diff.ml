let CANDIDATE_DALEK_SQUARE_DIFF_EXEC = dalek_field_window "candidate_dalek_square_diff_mc" 396 140;;

let DALEK_SQUARE_DIFF_TAC =
  let lanes = prove
   (`(!(hi:int64) (lo:int64). word_subword (word_join hi lo:int128) (0,64):int64 = lo /\
                   word_subword (word_join hi lo:int128) (64,64):int64 = hi) /\
     (!(hi:int64) (lo:int64). word_and (word 41538374868278602583751696737894399:int128) (word_join hi lo) =
       word_join (word_and hi (word 2251799813685247)) (word_and lo (word 2251799813685247)))`,
    CONV_TAC WORD_BLAST) in
  let extract = prove
   (`(!(a:int64). word_subword (word_zx a:int128) (0,64):int64 = a) /\
     (!(a:int64) (b:int64) (c:int64) (d:int64).
       word_subword (word_subword (word_join (word_join a b:int128) (word_join c d:int128):int256) (64,128):int128) (0,64):int64 = c /\
       word_subword (word_subword (word_join (word_join a b:int128) (word_join c d:int128):int256) (64,128):int128) (64,64):int64 = b)`,
     CONV_TAC WORD_BLAST) in
  let load off lo hi =
    let tm = vsubst [mk_small_numeral off,`off:num`;lo,`lo:num`;hi,`hi:num`]
      `read(memory :> bytes128(word_add sp (word off))) s0 = word_join (word hi:int64) (word lo:int64)` in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] in
  let normalize = CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[dalek_field51_bias] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun bounds -> if not(is_forall(concl bounds)) then failwith "limb bounds" else
    MAP_EVERY (fun n ->
      let i = mk_small_numeral n in let cond = SPEC i bounds in
      let limb = MP (SPECL [`aa:num->num`;`bb:num->num`;i] DALEK_FIELD51_RAW_WORD)
                    (MP cond (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl cond))))) in
      let reduced = el 2 (CONJUNCTS limb) in
      MAP_EVERY (ASSUME_TAC o normalize)
       (CONJUNCTS limb @ CONJUNCTS(MP (SPEC (lhand(concl reduced)) DALEK_FIELD51_WORD_BITS) reduced))) (0--4)) THEN
  REWRITE_TAC[C_ARGUMENTS;DALEK_FIELD51_AT_COMPONENTS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN ENSURES_INIT_TAC "s0" THEN
  EVERY [load 224 `aa 1:num` `aa 2:num`;load 240 `aa 3:num` `aa 4:num`;
         load 264 `bb 1:num` `bb 2:num`;load 280 `bb 3:num` `bb 4:num`;load 256 `bb 0:num` `bb 1:num`] THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_SQUARE_DIFF_EXEC (1--35) THEN ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT);WORD_ADD_ASSOC_CONSTS]) THEN
  RULE_ASSUM_TAC(CONV_RULE (DEPTH_CONV NUM_RED_CONV)) THEN ASM_REWRITE_TAC[lanes;extract] THEN
  ASM_REWRITE_TAC[dalek_field51_diff] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD;ADD_SYM;MULT_SYM];;

let CANDIDATE_DALEK_SQUARE_DIFF = prove
 (`!pc sp aa bb. aligned 16 sp /\ nonoverlapping (sp,880) (word pc,960) /\
      (!i. i<5 ==> aa i < 2 EXP 52 /\ bb i < 2 EXP 52)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_differential_mc /\ read PC s = word(pc+396) /\
           read SP s = sp /\ read X26 s = word_add sp (word 216) /\
           read X22 s = word 36028797018963952 /\ read X24 s = word 36028797018963664 /\
           read X25 s = word 19 /\ dalek_field51_at (word_add sp (word 216)) aa s /\
           dalek_field51_at (word_add sp (word 256)) bb s)
      (\s. read PC s = word(pc+1092) /\ read X30 s = word(pc+536) /\ read SP s = sp /\
           C_ARGUMENTS [word_add sp (word 56);word_add sp (word 176)] s /\ read X8 s = word_add sp (word 336) /\
           dalek_field51_at (word_add sp (word 296)) (dalek_field51_diff aa bb) s)
      (MAYCHANGE [PC;X0;X1;X8;X9;X10;X30] ,, MAYCHANGE [Q0;Q1;Q2;Q3;Q4] ,,
       MAYCHANGE [memory :> bytes(sp,48);memory :> bytes(word_add sp (word 296),40)] ,, MAYCHANGE [events])`,
  DALEK_SQUARE_DIFF_TAC);;
