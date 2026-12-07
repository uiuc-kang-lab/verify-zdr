(* The lookup table keeps the input point's first Niels representative in
   scratch while it computes 2dT with the linked radix-51 multiply. *)
let candidate_edwards_table_mc=define_word_list "candidate_edwards_table_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_EDWARDS_TABLE_BIN")));;
let CANDIDATE_EDWARDS_TABLE_EXEC=ARM_MK_EXEC_RULE candidate_edwards_table_mc;;
let edwards_table_slots=map(fun (n,off)->n,off-256+1792)edwards_add_slots;;
let edwards_table_difference =
 list_mk_conj(map2(fun r i->vsubst[mk_const("X"^string_of_int r,[]),`c:(armstate,int64)component`;mk_small_numeral i,`i:num`]
   `read (c:(armstate,int64)component) s=word(dalek_field51_diff y x i)`)[19;22;27;28;24](0--4));;
let CANDIDATE_EDWARDS_TABLE_INPUT =
 let s=`s:armstate` in let pre=mk_abs(s,list_mk_conj[
   `aligned_bytes_loaded s (word pc) candidate_edwards_table_mc /\ read PC s=word pc /\
    read SP s=word_add sp (word 1888) /\ read X0 s=point /\ read X8 s=out /\
    dalek_field51_at point x s /\ dalek_field51_at (word_add point (word 40)) y s /\
    dalek_field51_at (word_add point (word 80)) z s`;edwards_save_arguments edwards_table_slots]) in
 let post=mk_abs(s,list_mk_conj[
   `read PC s=word 0xb45f20 /\ read X30 s=word(pc+240) /\ read X0 s=word_add point (word 120) /\
    read X1 s=word 0xad4fe8 /\ read X8 s=word_add sp (word 1744) /\
    read SP s=sp /\ read X29 s=word_add sp (word 1792) /\ read X25 s=word_add sp (word 1624) /\
    read(memory :> bytes64 sp) s=out /\ read(memory :> bytes64(word_add sp (word 8))) s=point /\
    dalek_field51_at (word_add sp (word 1624)) (\i. y i + x i) s /\
    dalek_field51_at (word_add sp (word 1704)) z s`;edwards_table_difference;edwards_save_slots edwards_table_slots]) in
 let bound=`!i. i<5 ==> y i<2 EXP 52 /\ x i<2 EXP 52` in
 let limb j=let i=mk_small_numeral j in let both=MP(SPEC i(ASSUME bound))(EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<"(i,`5`)))) in
  let h=MP(SPECL[`y:num->num`;`x:num->num`;i] DALEK_FIELD51_RAW_WORD)both in let m=el 2(CONJUNCTS h) in
  MAP_EVERY(ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[dalek_field51_bias])
   (CONJUNCTS h @ CONJUNCTS(MP(SPEC(lhand(concl m))DALEK_FIELD51_WORD_BITS)m)) in
 let pair o' i=let r=mk_small_numeral o' and n=mk_small_numeral i and m=mk_small_numeral(i+1) in
   SUBGOAL_THEN(vsubst[r,`o':num`;n,`n:num`;m,`m:num`]
    `read(memory :> bytes128(word_add point (word o'))) s0=word_join(word((z:num->num) m):int64)(word(z n):int64)`)
    ASSUME_TAC THENL [ASM_REWRITE_TAC[el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS;ARITH];ALL_TAC] in
 GEN_ALL(prove(mk_imp(mk_conj(`pc=0xb46b08 /\ aligned 16 (sp:int64) /\ nonoverlapping(sp,1888)(word pc,1260) /\
     nonoverlapping(sp,1888)(point,160)`,bound),vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `ensures arm P Q (MAYCHANGE[PC;SP;X0;X1;X2;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;X18;
    X19;X22;X24;X25;X27;X28;X29;X30] ,, MAYCHANGE[Q0;Q1] ,, MAYCHANGE[memory :> bytes(sp,1888)] ,, MAYCHANGE[events])`),
  DISCH_THEN(fun g->let phys,b=CONJ_PAIR g in let loc,rest=CONJ_PAIR phys in STRIP_ASSUME_TAC rest THEN ASSUME_TAC b THEN MAP_EVERY limb (0--4) THEN REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ENSURES_INIT_TAC "s0" THEN pair 80 0 THEN pair 96 2 THEN
  ARM_STEPS_TAC CANDIDATE_EDWARDS_TABLE_EXEC (1--60) THEN ENSURES_FINAL_STATE_TAC THEN
  EVERY_ASSUM(fun h->try STRIP_ASSUME_TAC(REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;ARITH](MATCH_MP EDWARDS_VECTOR_HALVES h)) with Failure _->ALL_TAC) THEN
  ASM_REWRITE_TAC[dalek_field51_diff;ARITH;GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[loc;GSYM WORD_ADD;ADD_SYM;MULT_SYM;GSYM WORD_SUB] THEN REPEAT CONJ_TAC THEN CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN TRY(CONV_TAC WORD_RULE))));;
