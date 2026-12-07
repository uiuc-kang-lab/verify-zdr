(* The inlined extended-to-Niels conversion inside the seven-row loop. *)
let CANDIDATE_EDWARDS_TABLE_CONVERT_CALL =
 let s=`s:armstate` in
 let pre=`\s. aligned_bytes_loaded s (word pc) candidate_edwards_table_mc /\ read PC s=word(pc+864) /\
     read SP s=sp /\ read X27 s=word_add sp (word 1464) /\ read X28 s=word_add sp (word 1304) /\
     dalek_field51_at (word_add sp (word 1464)) x s /\ dalek_field51_at (word_add sp (word 1504)) y s /\
     dalek_field51_at (word_add sp (word 1544)) z s` in
 let regs=list_mk_conj(map2(fun r i->vsubst[mk_const("X"^string_of_int r,[]),`c:(armstate,int64)component`;mk_small_numeral i,`i:num`]
   `read (c:(armstate,int64)component) s=word(dalek_field51_diff y x i)`)[24;21;20;23;19](0--4)) in
 let post=mk_abs(s,mk_conj(`read PC s=word 0xb45f20 /\ read X30 s=word(pc+1080) /\
     read X0 s=word_add sp (word 1584) /\ read X1 s=word 0xad4fe8 /\ read X8 s=word_add sp (word 1424) /\
     dalek_field51_at (word_add sp (word 1304)) (\i. y i+x i) s /\ dalek_field51_at (word_add sp (word 1384)) z s`,regs)) in
 let bound=`!i. i<5 ==> y i<2 EXP 52 /\ x i<2 EXP 52` in
 let limb j=let i=mk_small_numeral j in let both=MP(SPEC i(ASSUME bound))(EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<"(i,`5`)))) in
  let h=MP(SPECL[`y:num->num`;`x:num->num`;i] DALEK_FIELD51_RAW_WORD)both in let m=el 2(CONJUNCTS h) in
  MAP_EVERY(ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[dalek_field51_bias])
   (CONJUNCTS h @ CONJUNCTS(MP(SPEC(lhand(concl m))DALEK_FIELD51_WORD_BITS)m)) in
 let pair o' i=let r=mk_small_numeral o' and n=mk_small_numeral i and m=mk_small_numeral(i+1) in
   SUBGOAL_THEN(vsubst[r,`o':num`;n,`n:num`;m,`m:num`]
    `read(memory :> bytes128(word_add sp (word o'))) s0=word_join(word((z:num->num) m):int64)(word(z n):int64)`)
    ASSUME_TAC THENL [ASM_REWRITE_TAC[el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS;ARITH];ALL_TAC] in
 GEN_ALL(prove(mk_imp(mk_conj(`pc=0xb46b08 /\ aligned 16 (sp:int64) /\ nonoverlapping(sp,1888)(word pc,1260)`,bound),
  vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
   `ensures arm P Q (MAYCHANGE[PC;X0;X1;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;X19;X20;X21;X23;X24;X30] ,,
    MAYCHANGE[Q0;Q1] ,, MAYCHANGE[memory :> bytes(word_add sp (word 1304),40);memory :> bytes(word_add sp (word 1384),40)] ,, MAYCHANGE[events])`),
  DISCH_THEN(fun g->let phys,b=CONJ_PAIR g in let loc,rest=CONJ_PAIR phys in STRIP_ASSUME_TAC rest THEN ASSUME_TAC b THEN MAP_EVERY limb (0--4) THEN REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ENSURES_INIT_TAC "s0" THEN pair 1544 0 THEN pair 1560 2 THEN
  ARM_STEPS_TAC CANDIDATE_EDWARDS_TABLE_EXEC (1--54) THEN ENSURES_FINAL_STATE_TAC THEN
  EVERY_ASSUM(fun h->try STRIP_ASSUME_TAC(REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;ARITH](MATCH_MP EDWARDS_VECTOR_HALVES h)) with Failure _->ALL_TAC) THEN
  ASM_REWRITE_TAC[dalek_field51_diff;ARITH;GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[loc;GSYM WORD_ADD;ADD_SYM;MULT_SYM;GSYM WORD_SUB] THEN REPEAT CONJ_TAC THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN TRY(CONV_TAC WORD_RULE))));;
