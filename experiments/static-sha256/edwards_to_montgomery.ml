(* Dalek converts Edwards projective coordinates to Montgomery u by computing
   (Z+Y)/(Z-Y). The input structure contains X,Y,Z,T, each five u64 limbs. *)
let candidate_edwards_to_montgomery_mc = define_word_list "candidate_edwards_to_montgomery_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_EDWARDS_TO_MONTGOMERY_BIN")));;
let CANDIDATE_EDWARDS_TO_MONT_EXEC = ARM_MK_EXEC_RULE candidate_edwards_to_montgomery_mc;;
let CANDIDATE_EDWARDS_TO_MONT_INPUTS = prove
 (`!pc sp point out y z fp lr r19 r20 r28.
   pc=0xb469e8 /\ aligned 16 sp /\ ALLPAIRS nonoverlapping [(sp,288)] [(word pc,288);(point,160)] /\
   (!i. i<5 ==> z i<2 EXP 52 /\ y i<2 EXP 52) ==> ensures arm
    (\s. aligned_bytes_loaded s (word pc) candidate_edwards_to_montgomery_mc /\ read PC s=word pc /\
         read SP s=word_add sp (word 288) /\ read X0 s=point /\ read X8 s=out /\
         read X19 s=r19 /\ read X20 s=r20 /\ read X28 s=r28 /\ read X29 s=fp /\ read X30 s=lr /\
         dalek_field51_at (word_add point (word 40)) y s /\ dalek_field51_at (word_add point (word 80)) z s)
    (\s. read PC s=word 0xb45384 /\ read X30 s=word(pc+208) /\ read SP s=sp /\
         read X19 s=out /\ read X20 s=word_add sp (word 120) /\ read X29 s=word_add sp (word 240) /\
         read X0 s=word_add sp (word 120) /\ read X1 s=word_add sp (word 40) /\
         dalek_field51_at sp (\i. z i + y i) s /\
         dalek_field51_at (word_add sp (word 40)) (dalek_field51_diff z y) s /\
         read (memory :> bytes64(word_add sp (word 240))) s=fp /\ read (memory :> bytes64(word_add sp (word 248))) s=lr /\
         read (memory :> bytes64(word_add sp (word 256))) s=r28 /\ read (memory :> bytes64(word_add sp (word 272))) s=r20 /\
         read (memory :> bytes64(word_add sp (word 280))) s=r19)
    (MAYCHANGE [PC;SP;X0;X1;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X20;X29;X30] ,,
     MAYCHANGE [memory :> bytes(sp,288)] ,, MAYCHANGE [events])`,
  let normalize=CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[dalek_field51_bias] in
  let limb bounds j=let i=mk_small_numeral j in
    let both=MP (SPEC i bounds) (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool` i `5`))) in
    let h=MP(SPECL[`z:num->num`;`y:num->num`;i] DALEK_FIELD51_RAW_WORD) both in
    let lim=el 2(CONJUNCTS h) in
    MAP_EVERY(ASSUME_TAC o normalize)(CONJUNCTS h @ CONJUNCTS(MP(SPEC(lhand(concl lim)) DALEK_FIELD51_WORD_BITS) lim)) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun g -> let phys,rest=CONJ_PAIR g in
    MP_TAC rest THEN REWRITE_TAC[ALL;ALLPAIRS] THEN STRIP_TAC THEN
    ASSUM_LIST(fun hs -> MAP_EVERY (limb(find (is_forall o concl) hs)) (0--4)) THEN
    REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_TO_MONT_EXEC (1--52) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[dalek_field51_diff] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD;ADD_SYM;MULT_SYM] THEN REWRITE_TAC[phys;WORD_ADD] THEN
    CONV_TAC(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN CONV_TAC WORD_RULE));;
