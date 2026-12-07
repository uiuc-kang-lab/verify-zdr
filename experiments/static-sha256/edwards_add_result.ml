(* The four multiply calls return PP, MM, TT=2dTt and ZZ=Zz.
   CompletedPoint stores (PP-MM, PP+MM, 2ZZ+TT, 2ZZ-TT). *)
let EDWARDS_DOUBLE_RAW_WORD =
 let th=SPEC_ALL DALEK_FIELD51_RAW_WORD in let _,q=dest_imp(concl th) in
 GEN_ALL(prove(mk_imp(`(x:num->num) i<2 EXP 53 /\ z i<2 EXP 52`,q),
   STRIP_TAC THEN REWRITE_TAC[dalek_field51_raw] THEN
   SUBGOAL_THEN `z i<=dalek_field51_bias i+x i /\ (dalek_field51_bias i+x i)-z i<2 EXP 56` STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[dalek_field51_bias] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
   ASM_REWRITE_TAC[WORD_SUB;WORD_ADD] THEN CONJ_TAC THEN CONV_TAC WORD_RULE));;
let CANDIDATE_EDWARDS_ADD_RESULT =
 let s=`s:armstate` in let pre=mk_abs(s,mk_conj(
  `aligned_bytes_loaded s (word pc) candidate_edwards_add_mc /\ read PC s=word(pc+276) /\
   read SP s=sp /\ read X29 s=word_add sp (word 256) /\ read X19 s=out /\
   read X22 s=word 36028797018963952 /\ read X23 s=word 36028797018963664 /\ read X24 s=word 19 /\
   dalek_field51_at (word_add sp (word 88)) pp s /\ dalek_field51_at (word_add sp (word 128)) mm s /\
   dalek_field51_at (word_add sp (word 168)) tt s /\ dalek_field51_at (word_add sp (word 208)) zz s`,edwards_save_slots edwards_add_slots)) in
 let post=mk_abs(s,mk_conj(
  `read PC s=lr /\ read SP s=word_add sp (word 352) /\ dalek_field51_at out (dalek_field51_diff pp mm) s /\
   dalek_field51_at (word_add out (word 40)) (\i. pp i+mm i) s /\
   dalek_field51_at (word_add out (word 80)) (\i. 2*zz i+tt i) s /\
   dalek_field51_at (word_add out (word 120)) (dalek_field51_diff (\i. 2*zz i) tt) s`,edwards_save_arguments edwards_add_slots)) in
 let normalize=CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[dalek_field51_bias] in
 let twice=`\i:num. zz i*2` in
 let limb bounds j=let i=mk_small_numeral j in
   let hp,hm,ht,hz=match CONJUNCTS(MP(SPEC i bounds)(EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool` i `5`)))) with
    | [p;m;t;z]->p,m,t,z | _->failwith "field bounds" in
   let hh=MP(SPECL [`pp:num->num`;`mm:num->num`;i] DALEK_FIELD51_RAW_WORD)(CONJ hp hm) in
   let hd=BETA_RULE(INST[twice,`x:num->num`;`tt:num->num`,`z:num->num`;i,`i:num`] (SPEC_ALL EDWARDS_DOUBLE_RAW_WORD)) in
   let wd=MP hd (CONJ(MATCH_MP(ARITH_RULE `!n. n<2 EXP 52 ==> n*2<2 EXP 53`)hz)ht) in
   let facts h=let li=el 2(CONJUNCTS h) in CONJUNCTS h @ CONJUNCTS(MP(SPEC(lhand(concl li)) DALEK_FIELD51_WORD_BITS)li) in
   MAP_EVERY(ASSUME_TAC o normalize)(facts hh @ facts wd) in
 let bounds=`!i. i<5 ==> pp i<2 EXP 52 /\ mm i<2 EXP 52 /\ tt i<2 EXP 52 /\ zz i<2 EXP 52` in
 GEN_ALL(prove(mk_imp(mk_conj(`aligned 16 (sp:int64) /\ nonoverlapping (out,160) (sp,352) /\ nonoverlapping (out,160) (word pc,628)`,bounds),
   vsubst[pre,`P:armstate->bool`;post,`Q:armstate->bool`]
   `ensures arm P Q (MAYCHANGE [PC;SP;X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;X16;X17;
     X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] ,,
     MAYCHANGE [memory :> bytes(out,160)] ,, MAYCHANGE [events])`),
   STRIP_TAC THEN MAP_EVERY(limb(ASSUME bounds))(0--4) THEN
   REWRITE_TAC[DALEK_FIELD51_AT_COMPONENTS;WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
   ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CANDIDATE_EDWARDS_ADD_EXEC (1--88) THEN ENSURES_FINAL_STATE_TAC THEN
   ASM_REWRITE_TAC[WORD_SHL_WORD;ARITH_RULE `2 EXP 1=2`;GSYM WORD_ADD;MULT_SYM] THEN
   ASM_REWRITE_TAC[dalek_field51_diff;ARITH] THEN
   CONV_TAC(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
   ASM_REWRITE_TAC[GSYM WORD_ADD;MULT_SYM;ADD_SYM] THEN REWRITE_TAC[WORD_ADD] THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE));;
