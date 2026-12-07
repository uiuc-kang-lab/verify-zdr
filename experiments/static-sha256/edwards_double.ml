(* Three source-coordinate squares and the square of X+Y use the same
   linked radix-51 pow2k leaf with public exponent one. *)
let candidate_edwards_double_mc = define_word_list "candidate_edwards_double_mc"
 (term_of_bytes(load_file(Sys.getenv "ZDR_CAND_EDWARDS_DOUBLE_BIN")));;
let CANDIDATE_EDWARDS_DOUBLE_EXEC = ARM_MK_EXEC_RULE candidate_edwards_double_mc;;
let edwards_double_slots = map(fun(n,o')->n,o'-32) edwards_add_slots;;
let edwards_double_live =
 `read SP s=sp /\ read X29 s=word_add sp (word 224) /\ read X19 s=out /\ read X20 s=point`;;
let CANDIDATE_EDWARDS_DOUBLE_ENTRY =
 let s=`s:armstate` in
 let pre=mk_abs(s,mk_conj(
  `aligned_bytes_loaded s (word pc) candidate_edwards_double_mc /\ read PC s=word pc /\
   read SP s=word_add sp (word 320) /\ read X0 s=point /\ read X8 s=out`,edwards_save_arguments edwards_double_slots)) in
 let post=mk_abs(s,list_mk_conj[
  `read PC s=word 0xb457d4 /\ read X30 s=word(pc+52) /\ read X0 s=point /\
   read X1 s=word 1 /\ read X8 s=word_add sp (word 8)`;edwards_double_live;edwards_save_slots edwards_double_slots]) in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
  `pc=0xb467b0 /\ aligned 16 sp /\ nonoverlapping (sp,320) (word pc,568) ==>
   ensures arm P Q (MAYCHANGE[PC;SP;X1;X8;X19;X20;X29;X30] ,, MAYCHANGE[memory :> bytes(sp,320)] ,, MAYCHANGE[events])`,
  DISCH_THEN(fun g->let loc,rest=CONJ_PAIR g in STRIP_ASSUME_TAC rest THEN ARM_SIM_TAC CANDIDATE_EDWARDS_DOUBLE_EXEC (1--13) THEN REWRITE_TAC[loc] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN CONV_TAC WORD_RULE)));;

let CANDIDATE_EDWARDS_DOUBLE_SQUARE_CALLS =
 let one (off,r,d,a)=let s=`s:armstate` and num=mk_small_numeral in
  let pre=mk_abs(s,mk_conj(vsubst[num off,`n:num`]
   `aligned_bytes_loaded s (word pc) candidate_edwards_double_mc /\ read PC s=word(pc+n)`,edwards_double_live)) in
  let post=mk_abs(s,vsubst[num r,`r:num`;num a,`a:num`;num d,`d:num`]
   `read PC s=word 0xb457d4 /\ read X30 s=word(pc+r) /\ read X1 s=word 1 /\
    read X8 s=word_add sp (word d) /\ read X0 s=word_add point (word a)`) in
  GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
   `pc=0xb467b0 ==> ensures arm P Q (MAYCHANGE[PC;X0;X1;X8;X30] ,, MAYCHANGE [events])`,
   DISCH_THEN(fun loc->ARM_SIM_TAC CANDIDATE_EDWARDS_DOUBLE_EXEC (1--4) THEN REWRITE_TAC[loc] THEN
   ASM_REWRITE_TAC[GSYM WORD_ADD;GSYM WORD_SUB;WORD_ADD_ASSOC_CONSTS] THEN
   CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN CONV_TAC WORD_RULE))) in
 map one [52,68,48,40;68,84,88,80];;

let edwards_double_twice_z =
 list_mk_conj(map2(fun r i-> vsubst[mk_const("X"^string_of_int r,[]),`c:(armstate,int64)component`;mk_small_numeral i,`i:num`]
    `read (c:(armstate,int64)component) s=word(2*zz(i:num))`) [23;22;21;20;24] (0--4));;
let EDWARDS_VECTOR_HALVES = prove
 (`!p (lo:int64) (hi:int64) s. read (memory :> bytes128 p) s=word_join hi lo ==>
    read (memory :> bytes64 p) s=lo /\ read (memory :> bytes64(word_add p (word 8))) s=hi`,
  REWRITE_TAC[el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun h->CONJ_TAC THENL
   [MP_TAC(AP_TERM `\v:int128. word_subword v (0,64):int64` h);
    MP_TAC(AP_TERM `\v:int128. word_subword v (64,64):int64` h)]) THEN
  SIMP_TAC[WORD_SUBWORD_JOIN_LOWER;WORD_SUBWORD_JOIN_UPPER;WORD_SUBWORD_TRIVIAL;
           DIMINDEX_128;DIMINDEX_64;ARITH]);;
let CANDIDATE_EDWARDS_DOUBLE_SUM_CALL =
 let s=`s:armstate` in let pre=mk_abs(s,list_mk_conj[
  `aligned_bytes_loaded s (word pc) candidate_edwards_double_mc /\ read PC s=word(pc+84)`;edwards_double_live;
  `dalek_field51_at point x s /\ dalek_field51_at (word_add point (word 40)) y s /\
   dalek_field51_at (word_add sp (word 88)) zz s`]) in
 let post=mk_abs(s,mk_conj(
  `read PC s=word 0xb457d4 /\ read X30 s=word(pc+172) /\ read X0 s=word_add sp (word 128) /\
   read X8 s=word_add sp (word 176) /\ read X1 s=word 1 /\
   dalek_field51_at (word_add sp (word 128)) (\i. x i + y i) s`,edwards_double_twice_z)) in
 GEN_ALL(prove(vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
 `pc=0xb467b0 /\ aligned 16 sp /\ nonoverlapping (sp,320) (word pc,568) /\
  nonoverlapping (sp,320) (point,120) ==> ensures arm P Q
  (MAYCHANGE[PC;X0;X1;X8;X9;X10;X11;X12;X13;X20;X21;X22;X23;X24;X30] ,, MAYCHANGE[Q0;Q1;Q2;Q3] ,,
   MAYCHANGE[memory :> bytes(word_add sp (word 128),40)] ,, MAYCHANGE[events])`,
 DISCH_THEN(fun h->let loc,rest=CONJ_PAIR h in STRIP_ASSUME_TAC rest THEN REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] THEN
 CONV_TAC NUM_REDUCE_CONV THEN ENSURES_INIT_TAC "s0" THEN
 let vec p f i state=let low=mk_comb(f,mk_small_numeral i) and high=mk_comb(f,mk_small_numeral (i+1)) in
  vsubst[p,`p:int64`;low,`lo:num`;high,`hi:num`;state,`a:armstate`]
   `read(memory :> bytes128 p) a=word_join (word hi:int64) (word lo:int64)` in
 MAP_EVERY(fun(p,f,i)->SUBGOAL_THEN (vec p f i `s0:armstate`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[el 1(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);WORD_ADD_ASSOC_CONSTS;ARITH];ALL_TAC])
   [`point:int64`,`x:num->num`,0;`word_add point (word 16):int64`,`x:num->num`,2;
    `word_add point (word 40):int64`,`y:num->num`,0;`word_add point (word 56):int64`,`y:num->num`,2] THEN
 ARM_STEPS_TAC CANDIDATE_EDWARDS_DOUBLE_EXEC (1--22) THEN ENSURES_FINAL_STATE_TAC THEN
 MAP_EVERY(fun(p,i)->SUBGOAL_THEN (vec p `\i:num. x i+y i` i `s22:armstate`)
  (STRIP_ASSUME_TAC o REWRITE_RULE[WORD_ADD_ASSOC_CONSTS;ARITH] o MATCH_MP EDWARDS_VECTOR_HALVES) THENL
   [ASM_SIMP_TAC[SIMD2;WORD_ADD;WORD_ADD_SYM;ARITH;WORD_ADD_ASSOC_CONSTS;WORD_SUBWORD_JOIN_LOWER;WORD_SUBWORD_JOIN_UPPER;WORD_SUBWORD_TRIVIAL;DIMINDEX_64;DIMINDEX_128];ALL_TAC])
  [`word_add sp (word 128):int64`,0;`word_add sp (word 144):int64`,2] THEN
 ASM_REWRITE_TAC[WORD_SHL_WORD;GSYM WORD_ADD;ARITH;usimd2;WORD_ADD_ASSOC_CONSTS] THEN
 CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIMINDEX_CONV)) THEN
 ASM_REWRITE_TAC[loc;ADD_SYM;MULT_SYM;WORD_ADD;WORD_ADD_SYM;WORD_SUBWORD_JOIN_SELF] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC WORD_RULE)));;
