(* After the two cross products return, Dalek forms DA+CB and DA-CB in
   consecutive stack slots. The next branch enters the square of DA+CB. *)
let dalek_field_window name offset length =
  let size = CONV_RULE (RAND_CONV LENGTH_CONV)
    (AP_TERM `LENGTH:(byte list)->num` candidate_dalek_differential_mc) in
  let _,slice,exec = mk_sublist_of_mc name candidate_dalek_differential_mc
    (mk_small_numeral offset,mk_small_numeral length) size in
  let loaded = UNDISCH(SPEC_ALL(ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE candidate_dalek_differential_mc slice offset)) in
  let decoded = Array.make (dest_small_numeral(rhs(concl size))) None in
  Array.iteri (fun i -> function None -> () | Some th ->
    let code = MATCH_MP (SPECL [`s:armstate`;mk_binary "+" (`pc:num`,mk_small_numeral offset)] th) loaded in
    decoded.(offset+i) <- Some(GENL [`s:armstate`;`pc:num`] (CONV_RULE (TOP_DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[GSYM ADD_ASSOC] (DISCH_ALL code))))) (snd exec);
  size,decoded;;

let CANDIDATE_DALEK_MIX_EXEC = dalek_field_window "candidate_dalek_cross_mix_mc" 552 168;;

let DALEK_FIELD_CROSS_MIX_TAC exact =
  let normalize = CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[dalek_field51_bias] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun bounds -> if not(is_forall(concl bounds)) then failwith "limb bounds" else
    MAP_EVERY (fun n ->
      let i = mk_small_numeral n in let cond = SPEC i bounds in
      let limb = MP (SPECL [`da:num->num`;`cb:num->num`;i] DALEK_FIELD51_RAW_WORD)
                    (MP cond (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl cond))))) in
      let reduced = el 2 (CONJUNCTS limb) in
      MAP_EVERY (ASSUME_TAC o normalize)
       (CONJUNCTS limb @ CONJUNCTS(MP (SPEC (lhand(concl reduced)) DALEK_FIELD51_WORD_BITS) reduced))) (0--4)) THEN
  REWRITE_TAC[C_ARGUMENTS;DALEK_FIELD51_AT_COMPONENTS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CANDIDATE_DALEK_MIX_EXEC (1--42) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[WORD_ADD;GSYM (WORD_REDUCE_CONV `word_neg(word 776:int64)`)] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  (if exact then ALL_TAC else MATCH_MP_TAC DALEK_FIELD51_PAIR) THEN ASM_REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[dalek_field51_diff] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD;ADD_SYM;MULT_SYM];;

let CANDIDATE_DALEK_CROSS_MIX = prove
 (`!pc sp da cb. aligned 16 sp /\ nonoverlapping (sp,880) (word pc,960) /\
      (!i. i<5 ==> da i < 2 EXP 52 /\ cb i < 2 EXP 52)
    ==> ensures arm
      (\s. aligned_bytes_loaded s (word pc) candidate_dalek_differential_mc /\ read PC s = word(pc+552) /\
           read SP s = sp /\ read X22 s = word 36028797018963952 /\ read X24 s = word 36028797018963664 /\
           read X25 s = word 19 /\ dalek_field51_at (word_add sp (word 336)) da s /\
           dalek_field51_at (word_add sp (word 376)) cb s)
      (\s. read PC s = word_sub (word pc) (word 776) /\ read X30 s = word(pc+720) /\ read SP s = sp /\
           C_ARGUMENTS [word_add sp (word 416);word 1] s /\ read X8 s = word_add sp (word 496) /\
           dalek_field51_sum_difference (word_add sp (word 416)) (word_add sp (word 456)) da cb s)
      (MAYCHANGE [PC;X0;X1;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X30] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 416),80)] ,, MAYCHANGE [events])`,
  DALEK_FIELD_CROSS_MIX_TAC false);;
